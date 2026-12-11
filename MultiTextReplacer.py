# Application: MultiTextReplacer - 複数行テキスト一括置換
# Version: 1.4.0.0
# マイナーバージョン(2桁目)を +1: 機種依存文字の実体参照変換拡張・絵文字検出拡張・高DPI(PerMonitorV2)対応・設定読込元選択・旧DB削除/移行時確認・レクチャー用バックアップ削除のため
# - 機種依存文字の数値文字実体参照(&#数値;)変換をD&D・貼付・置換実行へ拡張し、対象文字を拡充
# - 絵文字・特殊文字の検出範囲を拡張（ZWJ・異体字選択子等）
# - 高DPIスケーリングの初期化をPerMonitorV2優先へ改善
# - 複数箇所に設定ファイルがある場合の読込元選択ダイアログ追加（縦横スクロールバー・×ボタン/Alt+F4抑止）
# - .json存在時の旧DB削除確認および.db→.json移行時の旧DB扱い選択（削除/退避して削除/残す）・実パス＆-wal/-shm対象化・リトライ/ロック案内を追加
# - レクチャーモード終了時の練習用バックアップデータ削除処理を追加
# - ショートカット・貼付イベント登録のスコープ整理および不要コードの除去
#
# Copyright (c) 2016-2026 しくいちの散歩道
# License: GNU General Public License v3 (GNUv3)
# Repository: https://github.com/shikuichi/MultiTextReplacer


APP_VERSION = "1.4.0.0"
DEVELOPMENT_STATUS = "active"  # 継続開発中

import contextlib
import copy
import csv
import ctypes
import datetime
import difflib
import fnmatch
import gc
import json
import math
import os
import queue
import re
import shlex
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import tkinter.font as tkfont
from ctypes import wintypes
from pathlib import Path
from tkinter import filedialog, ttk

# File timestamp restoration attributes
_FILE_WRITE_ATTRIBUTES = 0x0100
_OPEN_EXISTING = 3
_FILE_FLAG_BACKUP_SEMANTICS = 0x02000000
_INVALID_HANDLE_VALUE = wintypes.HANDLE(-1).value
_BACKUP_FOLDER_PREFIX = "mtr_bk_"
_CONFIG_BASENAME = "multitext_replacer_config"
_LOCATOR_FILENAME = "storage_location.db"
_DEFAULT_SETTING_DIRNAME = "setting"

# Windows WM_DROPFILES constants & WNDPROC signature
_WM_DROPFILES = 0x0233
_GWL_WNDPROC = -4
_WNDPROC = ctypes.WINFUNCTYPE(
    ctypes.c_ssize_t,
    wintypes.HWND,
    ctypes.c_uint,
    wintypes.WPARAM,
    wintypes.LPARAM,
)

# Pattern for emoji, supplementary plane, and environment-sensitive characters
_EMOJI_PATTERN = re.compile(
    "["
    "\u200D"
    "\u203C\u2049"
    "\u2122\u2139"
    "\u2194-\u2199\u21A9-\u21AA"
    "\u231A-\u231B"
    "\u2328"
    "\u23CF"
    "\u23E9-\u23F3\u23F8-\u23FA"
    "\u24C2"
    "\u25AA-\u25AB\u25B6\u25C0"
    "\u25FB-\u25FE"
    "\u2600-\u27BF"
    "\u2934-\u2935"
    "\u2B05-\u2B07\u2B1B-\u2B1C"
    "\u2B50\u2B55"
    "\u3030\u303D"
    "\u3297\u3299"
    "\uFE0E-\uFE0F"
    "\U0001F004"
    "\U0001F0CF"
    "\U0001F170-\U0001F171"
    "\U0001F17E-\U0001F17F"
    "\U0001F18E"
    "\U0001F191-\U0001F19A"
    "\U0001F1E6-\U0001F1FF"
    "\U0001F201-\U0001F202"
    "\U0001F21A"
    "\U0001F22F"
    "\U0001F232-\U0001F23A"
    "\U0001F250-\U0001F251"
    "\U0001F300-\U0001F5FF"
    "\U0001F3FB-\U0001F3FF"
    "\U0001F600-\U0001F64F"
    "\U0001F680-\U0001F6FF"
    "\U0001F7E0-\U0001F7EB"
    "\U0001F7F0"
    "\U0001F900-\U0001F9FF"
    "\U0001FA70-\U0001FAFF"
    "\U00010000-\U0010FFFF"
    "]",
    flags=re.UNICODE,
)

# Machine-dependent character pattern (converted only when explicitly enabled & confirmed)
_DEPENDENT_CHAR_PATTERN = re.compile(
    "["
    "\u2116\u2121"
    "\u2160-\u2188"
    "\u2190-\u21FF"
    "\u2200-\u22FF"
    "\u2460-\u24FF"
    "\u25A0-\u27BF"
    "\u3200-\u32FF"
    "\u3300-\u33FF"
    "\uF900-\uFAFF"
    "\uFFE0-\uFFE6"
    "\u9AD9\u5D0E\u798B\u5165\u52DD\u5358\u53F6\u568E"
    "\U0001F000-\U0001FAFF"
    "\U00020000-\U0002A6DF"
    "]",
    flags=re.UNICODE,
)

def _is_dependent_or_non_cp932_char(ch: str) -> bool:
    """機種依存文字または Shift_JIS (CP932) で表現できない文字かを判定"""
    if not ch or ch in ("\r", "\n", "\t"):
        return False
    if _DEPENDENT_CHAR_PATTERN.match(ch):
        return True
    try:
        ch.encode("cp932")
        return False
    except UnicodeEncodeError:
        return True

def find_machine_dependent_chars(text: str) -> list[str]:
    """機種依存文字を重複なしで抽出"""
    if not text:
        return []
    found: list[str] = []
    seen: set[str] = set()
    for ch in text:
        if _is_dependent_or_non_cp932_char(ch) and ch not in seen:
            seen.add(ch)
            found.append(ch)
    return found

def convert_dependent_chars_to_entities(text: str, targets: list[str] | None = None) -> str:
    """指定文字（または検出された機種依存文字）を数値文字実体参照（&#コード;）へ変換"""
    if not text:
        return text
    target_set = set(targets) if targets is not None else set(find_machine_dependent_chars(text))
    if not target_set:
        return text
    return "".join(f"&#{ord(ch)};" if ch in target_set else ch for ch in text)

REGEX_MODE_SEARCH_ONLY = "search_only"
REGEX_MODE_REPLACE_ONLY = "replace_only"
REGEX_MODE_BOTH = "both"
REGEX_MODE_OPTIONS = [
    "検索のみ（正規表現検索 → 通常置換）",
    "置換後のみ（通常検索 → 正規表現置換）",
    "両方（正規表現検索 → 正規表現置換）",
]
def regex_mode_to_key(label: str | None) -> str:
    """表示ラベルまたはモード文字列を内部キー（search_only / replace_only / both）へ正規化"""
    val = (label or "").strip()
    if val in (REGEX_MODE_SEARCH_ONLY, REGEX_MODE_REPLACE_ONLY, REGEX_MODE_BOTH):
        return val
    if val.startswith("置換後のみ"):
        return REGEX_MODE_REPLACE_ONLY
    if val.startswith("両方"):
        return REGEX_MODE_BOTH
    return REGEX_MODE_SEARCH_ONLY

def regex_key_to_label(key: str | None) -> str:
    """内部正規表現モードキーを UI 表示用の選択肢ラベルへ変換"""
    k = regex_mode_to_key(key)
    if k == REGEX_MODE_REPLACE_ONLY:
        return REGEX_MODE_OPTIONS[1]
    if k == REGEX_MODE_BOTH:
        return REGEX_MODE_OPTIONS[2]
    return REGEX_MODE_OPTIONS[0]

def build_regex_flags(multiline: bool = True, dotall: bool = False, ignorecase: bool = False) -> int:
    """指定された真偽値オプションから re モジュールのフラグビットマスクを構築"""
    flags = 0
    if multiline:
        flags |= re.MULTILINE
    if dotall:
        flags |= re.DOTALL
    if ignorecase:
        flags |= re.IGNORECASE
    return flags

def compile_search_regex(
    search_str: str,
    multiline: bool = True,
    dotall: bool = False,
    ignorecase: bool = False,
) -> tuple[re.Pattern | None, str | None]:
    """検索パターンをコンパイルし、(コンパイル済みPattern, エラーメッセージ) を返す"""
    if search_str == "":
        return None, "検索パターンが空です。"
    try:
        compiled = re.compile(
            search_str,
            flags=build_regex_flags(multiline=multiline, dotall=dotall, ignorecase=ignorecase),
        )
        return compiled, None
    except re.error as exc:
        return None, f"正規表現の構文エラー: {exc}"
def _unescape_replacement_text(text: str) -> str:
    """置換文字列内のエスケープ（\\n, \\t, \\\\, \\xHH, \\uHHHH など）を実文字へ展開し、後方参照（\\1, \\g<name>）は保持"""
    if not text or "\\" not in text:
        return text
    out: list[str] = []
    i = 0
    n = len(text)
    escape_map = {
        "n": "\n", "r": "\r", "t": "\t", "a": "\a", "b": "\b", "f": "\f", "v": "\v",
    }
    while i < n:
        ch = text[i]
        if ch != "\\" or i + 1 >= n:
            out.append(ch)
            i += 1
            continue
        nxt = text[i + 1]
        if nxt in escape_map:
            out.append(escape_map[nxt])
            i += 2
        elif nxt == "\\":
            # リテラルのバックスラッシュ1文字へ展開
            out.append("\\")
            i += 2
        elif nxt in ("1", "2", "3", "4", "5", "6", "7", "8", "9"):
            # グループ後方参照は re.sub 側で解決させるためそのまま残す
            out.append("\\" + nxt)
            i += 2
        elif nxt == "g" and i + 2 < n and text[i + 2] == "<":
            close_idx = text.find(">", i + 3)
            if close_idx != -1:
                out.append(text[i : close_idx + 1])
                i = close_idx + 1
            else:
                out.append("\\" + nxt)
                i += 2
        elif nxt == "x" and i + 3 < n:
            try:
                out.append(chr(int(text[i + 2 : i + 4], 16)))
                i += 4
            except ValueError:
                out.append("\\" + nxt)
                i += 2
        elif nxt == "u" and i + 5 < n:
            try:
                out.append(chr(int(text[i + 2 : i + 6], 16)))
                i += 6
            except ValueError:
                out.append("\\" + nxt)
                i += 2
        else:
            out.append("\\" + nxt)
            i += 2
    return "".join(out)

_BACKREF_TOKEN_PATTERN = re.compile(r"\\(?:[1-9]|g<[^>]+>)")

def _prepare_regex_sub_template(unescaped_repl: str) -> str:
    """展開済み置換文字列から後方参照トークンのみを保護し、リテラルのバックスラッシュを re.sub 用にエスケープ"""
    parts: list[str] = []
    last = 0
    for m in _BACKREF_TOKEN_PATTERN.finditer(unescaped_repl):
        parts.append(unescaped_repl[last : m.start()].replace("\\", "\\\\"))
        parts.append(m.group(0))
        last = m.end()
    parts.append(unescaped_repl[last:].replace("\\", "\\\\"))
    return "".join(parts)
def count_and_replace_text(
    norm_content: str,
    search_str: str,
    replace_str: str,
    regex_enabled: bool = False,
    regex_mode: str = REGEX_MODE_BOTH,
    regex_multiline: bool = True,
    regex_dotall: bool = False,
    regex_ignorecase: bool = False,
    compiled_pattern: re.Pattern | None = None,
) -> tuple[int, str, str | None]:
    """LF正規化済みテキストに対して一致件数の集計と置換を実行し、(件数, 置換後文字列, エラー) を返す"""
    norm_search = search_str.replace("\r\n", "\n").replace("\r", "\n")
    norm_replace = replace_str.replace("\r\n", "\n").replace("\r", "\n")
    mode_key = regex_mode_to_key(regex_mode)

    use_search_regex = bool(regex_enabled and mode_key in (REGEX_MODE_SEARCH_ONLY, REGEX_MODE_BOTH))
    use_replace_regex = bool(regex_enabled and mode_key in (REGEX_MODE_REPLACE_ONLY, REGEX_MODE_BOTH))

    if use_search_regex:
        pat = compiled_pattern
        if pat is None:
            pat, err = compile_search_regex(
                norm_search,
                multiline=regex_multiline,
                dotall=regex_dotall,
                ignorecase=regex_ignorecase,
            )
            if err or pat is None:
                return 0, norm_content, err or "正規表現コンパイルエラー"
        matches = list(pat.finditer(norm_content))
        match_count = len(matches)
        if match_count <= 0:
            return 0, norm_content, None

        if use_replace_regex:
            expanded_repl = _prepare_regex_sub_template(
                _unescape_replacement_text(norm_replace)
            )
            try:
                replaced_text = pat.sub(expanded_repl, norm_content)
            except re.error as exc:
                return match_count, norm_content, f"置換パターンの展開エラー: {exc}"
        else:
            # 置換後を通常文字列として扱う場合はバックスラッシュをエスケープしてリテラル化
            literal_repl = norm_replace.replace("\\", "\\\\")
            replaced_text = pat.sub(literal_repl, norm_content)
        return match_count, replaced_text, None

    if not norm_search:
        return 0, norm_content, None

    match_count = norm_content.count(norm_search)
    if match_count <= 0:
        return 0, norm_content, None

    if use_replace_regex:
        expanded_only = _unescape_replacement_text(norm_replace)
        replaced_text = norm_content.replace(norm_search, expanded_only)
    else:
        replaced_text = norm_content.replace(norm_search, norm_replace)

    return match_count, replaced_text, None

# Built-in syntax highlight definitions for 10 major languages
CUSTOM_SYNTAX_SPECS: dict[str, dict] = {
    "HTML": {
        "label": "HTML",
        "rules": [
            {"name": "html_comment", "pattern": r"<!--[\s\S]*?-->", "fg": "#64748b", "bg": "#f1f5f9"},
            {"name": "html_tag", "pattern": r"</?[A-Za-z0-9:-]+|/?\s*>", "fg": "#2563eb", "bold": True},
            {"name": "html_attr_name", "pattern": r"\s([A-Za-z_:][-A-Za-z0-9_:.]*)(?=\s*=)", "group": 1, "fg": "#7c3aed"},
            {"name": "html_attr_val", "pattern": r'=\s*("[^"]*"|\'[^\']*\')', "group": 1, "fg": "#059669"},
            {"name": "html_entity", "pattern": r"&[A-Za-z0-9#]+;", "fg": "#d97706"},
        ],
    },
    "CSS": {
        "label": "CSS",
        "rules": [
            {"name": "css_comment", "pattern": r"/\*[\s\S]*?\*/", "fg": "#64748b", "bg": "#f1f5f9"},
            {"name": "css_at_rule", "pattern": r"@[A-Za-z-]+", "fg": "#7c3aed", "bold": True},
            {"name": "css_prop", "pattern": r"([A-Za-z-]+)\s*:", "group": 1, "fg": "#2563eb"},
            {"name": "css_hex", "pattern": r"#[0-9A-Fa-f]{3,8}\b", "fg": "#059669"},
            {"name": "css_string", "pattern": r'"[^"]*"|\'[^\']*\'', "fg": "#d97706"},
        ],
    },
    "Python": {
        "label": "Python",
        "rules": [
            {"name": "py_comment", "pattern": r"#[^\n]*", "fg": "#64748b"},
            {"name": "py_string", "pattern": r'"""[\s\S]*?"""|\'\'\'[\s\S]*?\'\'\'|"[^"\n]*"|\'[^\'\\n]*\'', "fg": "#059669"},
            {"name": "py_keyword", "pattern": r"\b(def|class|return|if|elif|else|for|while|try|except|finally|with|as|import|from|pass|break|continue|lambda|yield|async|await|True|False|None|and|or|not|in|is)\b", "fg": "#2563eb", "bold": True},
            {"name": "py_decorator", "pattern": r"@[A-Za-z_][A-Za-z0-9_.]*", "fg": "#7c3aed"},
            {"name": "py_number", "pattern": r"\b\d+(?:_\d+)*(?:\.\d+)?\b", "fg": "#d97706"},
        ],
    },
    "JavaScript": {
        "label": "JavaScript",
        "rules": [
            {"name": "js_comment", "pattern": r"//[^\n]*|/\*[\s\S]*?\*/", "fg": "#64748b"},
            {"name": "js_string", "pattern": r"`[\s\S]*?`|\"[^\"\n]*\"|'[^'\n]*'", "fg": "#059669"},
            {"name": "js_keyword", "pattern": r"\b(const|let|var|function|return|if|else|for|while|switch|case|break|continue|try|catch|finally|throw|new|class|extends|import|export|from|default|async|await|true|false|null|undefined)\b", "fg": "#2563eb", "bold": True},
            {"name": "js_number", "pattern": r"\b\d+(?:\.\d+)?\b", "fg": "#d97706"},
        ],
    },
    "TypeScript": {
        "label": "TypeScript",
        "rules": [
            {"name": "ts_comment", "pattern": r"//[^\n]*|/\*[\s\S]*?\*/", "fg": "#64748b"},
            {"name": "ts_string", "pattern": r"`[\s\S]*?`|\"[^\"\n]*\"|'[^'\n]*'", "fg": "#059669"},
            {"name": "ts_keyword", "pattern": r"\b(interface|type|enum|namespace|declare|readonly|public|private|protected|const|let|var|function|return|if|else|for|while|class|extends|implements|import|export|from|async|await|true|false|null|undefined)\b", "fg": "#2563eb", "bold": True},
            {"name": "ts_type", "pattern": r":\s*([A-Za-z_][A-Za-z0-9_<>\[\]|& ]*)", "group": 1, "fg": "#7c3aed"},
        ],
    },
    "JSON": {
        "label": "JSON",
        "rules": [
            {"name": "json_key", "pattern": r'("(?:\\.|[^"\\])*")\s*:', "group": 1, "fg": "#2563eb", "bold": True},
            {"name": "json_string", "pattern": r':\s*("(?:\\.|[^"\\])*")', "group": 1, "fg": "#059669"},
            {"name": "json_literal", "pattern": r"\b(true|false|null)\b", "fg": "#7c3aed", "bold": True},
            {"name": "json_number", "pattern": r"-?\b\d+(?:\.\d+)?(?:[eE][+-]?\d+)?\b", "fg": "#d97706"},
        ],
    },
    "XML": {
        "label": "XML",
        "rules": [
            {"name": "xml_comment", "pattern": r"<!--[\s\S]*?-->", "fg": "#64748b", "bg": "#f1f5f9"},
            {"name": "xml_tag", "pattern": r"</?[A-Za-z0-9:._-]+|/?\s*>", "fg": "#2563eb", "bold": True},
            {"name": "xml_attr", "pattern": r"\s([A-Za-z_:][-A-Za-z0-9_:.]*)(?=\s*=)", "group": 1, "fg": "#7c3aed"},
            {"name": "xml_val", "pattern": r'=\s*("[^"]*"|\'[^\']*\')', "group": 1, "fg": "#059669"},
        ],
    },
    "SQL": {
        "label": "SQL",
        "rules": [
            {"name": "sql_comment", "pattern": r"--[^\n]*|/\*[\s\S]*?\*/", "fg": "#64748b"},
            {"name": "sql_keyword", "pattern": r"(?i)\b(SELECT|INSERT|UPDATE|DELETE|FROM|WHERE|JOIN|LEFT|RIGHT|INNER|ON|GROUP|BY|ORDER|HAVING|LIMIT|CREATE|ALTER|DROP|TABLE|INDEX|VALUES|SET|INTO|AND|OR|NOT|NULL|AS|DISTINCT|CASE|WHEN|THEN|ELSE|END)\b", "fg": "#2563eb", "bold": True},
            {"name": "sql_string", "pattern": r"'(?:''|[^'])*'", "fg": "#059669"},
            {"name": "sql_number", "pattern": r"\b\d+(?:\.\d+)?\b", "fg": "#d97706"},
        ],
    },
    "PHP": {
        "label": "PHP",
        "rules": [
            {"name": "php_comment", "pattern": r"//[^\n]*|#[^\n]*|/\*[\s\S]*?\*/", "fg": "#64748b"},
            {"name": "php_var", "pattern": r"\$[A-Za-z_][A-Za-z0-9_]*", "fg": "#7c3aed", "bold": True},
            {"name": "php_keyword", "pattern": r"\b(function|class|public|private|protected|static|return|if|elseif|else|foreach|for|while|switch|case|break|echo|print|require|include|namespace|use|true|false|null)\b", "fg": "#2563eb", "bold": True},
            {"name": "php_string", "pattern": r'"[^"\n]*"|\'[^\'\n]*\'', "fg": "#059669"},
        ],
    },
    "Shell": {
        "label": "Shell",
        "rules": [
            {"name": "sh_comment", "pattern": r"#[^\n]*", "fg": "#64748b"},
            {"name": "sh_var", "pattern": r"\$\{?[A-Za-z0-9_]+\}?", "fg": "#7c3aed", "bold": True},
            {"name": "sh_keyword", "pattern": r"\b(if|then|else|elif|fi|for|in|do|done|while|case|esac|function|return|export|local|echo|read|exit|set|unset)\b", "fg": "#2563eb", "bold": True},
            {"name": "sh_string", "pattern": r'"[^"\n]*"|\'[^\'\n]*\'', "fg": "#059669"},
        ],
    },
}

def resolve_app_base_dir() -> str:
    """アプリ本体（.exe または .py）があるフォルダを返す"""
    onefile_parent = os.environ.get("NUITKA_ONEFILE_PARENT", "").strip()
    if onefile_parent and os.path.isfile(onefile_parent):
        return os.path.dirname(os.path.realpath(os.path.abspath(onefile_parent)))

    if getattr(sys, "frozen", False):
        if sys.executable and not is_temp_path(sys.executable):
            return os.path.dirname(os.path.realpath(os.path.abspath(sys.executable)))

    if sys.argv and sys.argv[0]:
        argv0 = os.path.abspath(sys.argv[0])
        if os.path.isfile(argv0) and not is_temp_path(argv0):
            return os.path.dirname(os.path.realpath(argv0))

    if not is_temp_path(__file__):
        return os.path.dirname(os.path.realpath(os.path.abspath(__file__)))

    return os.path.dirname(os.path.realpath(os.path.abspath(sys.executable)))

def is_temp_path(path: str) -> bool:
    """指定パスがシステムやユーザーのテンポラリ領域配下か判定"""
    if not path:
        return False
    try:
        abs_p = os.path.normcase(os.path.realpath(os.path.abspath(path)))
        temp_roots = {
            os.path.normcase(os.path.realpath(os.path.abspath(tempfile.gettempdir()))),
        }
        for env_key in ("TEMP", "TMP"):
            env_val = os.environ.get(env_key, "").strip()
            if env_val:
                temp_roots.add(os.path.normcase(os.path.realpath(os.path.abspath(env_val))))
        for root in temp_roots:
            if not root:
                continue
            try:
                common = os.path.commonpath([root, abs_p])
                if common == root:
                    return True
            except ValueError:
                continue
    except OSError:
        return False
    return False

def is_protected_install_dir(dir_path: str) -> bool:
    """Program Files 等の保護領域に設置されているか判定"""
    if not dir_path:
        return False
    try:
        abs_p = os.path.normcase(os.path.realpath(os.path.abspath(dir_path)))
        protected_roots: set[str] = set()
        for env_key in ("ProgramFiles", "ProgramFiles(x86)", "ProgramW6432", "windir", "SystemRoot"):
            env_val = os.environ.get(env_key, "").strip()
            if env_val:
                protected_roots.add(os.path.normcase(os.path.realpath(os.path.abspath(env_val))))
        for fallback_root in (r"C:\Program Files", r"C:\Program Files (x86)", r"C:\Windows"):
            protected_roots.add(os.path.normcase(os.path.realpath(os.path.abspath(fallback_root))))

        for root in protected_roots:
            if not root:
                continue
            try:
                if os.path.commonpath([root, abs_p]) == root:
                    return True
            except ValueError:
                continue
    except OSError:
        return True
    return False

def get_user_app_data_dir() -> str:
    """ユーザー領域のアプリデータルートを返す"""
    local_app_data = os.environ.get("LOCALAPPDATA", "").strip()
    if local_app_data and not is_temp_path(local_app_data):
        return os.path.normpath(os.path.join(local_app_data, "MultiTextReplacer"))
    return os.path.normpath(os.path.join(str(Path.home()), ".multitext_replacer"))

def get_user_settings_dir() -> str:
    """ユーザー領域の設定フォルダを返す"""
    return os.path.normpath(os.path.join(get_user_app_data_dir(), _DEFAULT_SETTING_DIRNAME))

def get_user_backup_dir() -> str:
    """ユーザー領域の既定バックアップフォルダを返す"""
    return os.path.normpath(os.path.join(get_user_app_data_dir(), "backups"))

def is_dir_writable(dir_path: str) -> bool:
    """指定ディレクトリを作成・書き込み可能かテストする"""
    if not dir_path:
        return False
    try:
        os.makedirs(dir_path, exist_ok=True)
        test_name = f".mtr_wtest_{os.getpid()}_{threading.get_ident()}.tmp"
        test_file = os.path.join(dir_path, test_name)
        with open(test_file, "w", encoding="utf-8") as f:
            f.write("ok")
        os.remove(test_file)
        return True
    except OSError:
        return False

def is_restricted_write_location(app_base_dir: str) -> bool:
    """書き込みが制限されそうな設置場所か判定"""
    if is_protected_install_dir(app_base_dir):
        return True
    if not is_dir_writable(app_base_dir):
        return True
    if not is_dir_writable(os.path.join(app_base_dir, _DEFAULT_SETTING_DIRNAME)):
        return True
    return False

def load_merged_syntax_specs(ext_file_path: str | None) -> tuple[dict[str, dict], str | None]:
    """内蔵の10言語定義と外部JSON定義ファイルを統合して返す（重複・優先度競合を抑制）"""
    merged = copy.deepcopy(CUSTOM_SYNTAX_SPECS)
    raw_path = (ext_file_path or "").strip()
    if not raw_path:
        return merged, None

    if not os.path.isfile(raw_path):
        return merged, f"外部シンタックス定義ファイルが見つかりません:\n{raw_path}"

    try:
        with open(raw_path, "r", encoding="utf-8") as f:
            data = json.load(f)
    except Exception as exc:
        return merged, f"外部シンタックス定義ファイルの読み込みに失敗しました:\n{exc}"

    if not isinstance(data, dict):
        return merged, "外部シンタックス定義のルートはオブジェクト形式（辞書）である必要があります。"

    for lang_key, spec_val in data.items():
        if not isinstance(lang_key, str) or not isinstance(spec_val, dict):
            continue
        rules_raw = spec_val.get("rules", [])
        if not isinstance(rules_raw, list):
            continue
        valid_rules: list[dict] = []
        seen_names: set[str] = set()
        for idx, rule in enumerate(rules_raw):
            if not isinstance(rule, dict):
                continue
            pat = rule.get("pattern")
            name = rule.get("name")
            if not isinstance(pat, str) or not pat or not isinstance(name, str) or not name:
                continue
            try:
                re.compile(pat)
            except re.error:
                continue
            cleaned_rule = dict(rule)
            base_name = name.strip()
            if base_name in seen_names:
                base_name = f"{base_name}_ext_{idx}"
            seen_names.add(base_name)
            cleaned_rule["name"] = base_name
            valid_rules.append(cleaned_rule)

        label = spec_val.get("label")
        if not isinstance(label, str) or not label.strip():
            label = lang_key.upper()

        if lang_key in merged and spec_val.get("append", False):
            merged[lang_key]["label"] = label
            existing_names = {r.get("name") for r in merged[lang_key]["rules"]}
            existing_pats = {r.get("pattern") for r in merged[lang_key]["rules"]}
            for r_item in valid_rules:
                if r_item.get("pattern") in existing_pats:
                    continue
                if r_item["name"] in existing_names:
                    r_item["name"] = f"ext_{r_item['name']}"
                existing_names.add(r_item["name"])
                existing_pats.add(r_item.get("pattern"))
            prepend = bool(spec_val.get("prepend", False))
            if prepend:
                merged[lang_key]["rules"] = valid_rules + merged[lang_key]["rules"]
            else:
                merged[lang_key]["rules"].extend(valid_rules)
        else:
            merged[lang_key] = {
                "label": label,
                "rules": valid_rules,
            }

    return merged, None

def is_graphical_special_char(ch: str) -> str | None:
    """絵文字や補助面文字・環境差の出やすい記号を判定し種別を返す"""
    if not ch:
        return None
    if ch in ("\u200D", "\uFE0E", "\uFE0F") or _EMOJI_PATTERN.match(ch):
        return "emoji"
    code = ord(ch)
    if (0xE000 <= code <= 0xF8FF) or (0xF0000 <= code <= 0xFFFFD) or (0x100000 <= code <= 0x10FFFD):
        return "ext_glyph"
    if code in (0x2015, 0x2212, 0x301C, 0xFF5E, 0x00A2, 0x00A3, 0x00AC) or (0x2190 <= code <= 0x21FF):
        return "ext_glyph"
    return None


class FileDateSnapshot:
    """書き込み前のファイル日時スナップショット"""

    def __init__(self, stat_result: os.stat_result):
        self.atime_ns: int = stat_result.st_atime_ns
        self.mtime_ns: int = stat_result.st_mtime_ns
        self.ctime_ns: int = getattr(stat_result, "st_ctime_ns", stat_result.st_mtime_ns)

def _ns_to_filetime(ns: int) -> wintypes.FILETIME:
    """ナノ秒単位のタイムスタンプをファイル時刻構造体へ変換"""
    epoch_as_filetime = 116444736000000000
    intervals = epoch_as_filetime + (ns // 100)
    return wintypes.FILETIME(intervals & 0xFFFFFFFF, (intervals >> 32) & 0xFFFFFFFF)

def capture_file_dates(file_path: str) -> FileDateSnapshot:
    """対象ファイルの現在の日時を取得"""
    return FileDateSnapshot(os.stat(file_path))

def restore_file_dates(
    file_path: str,
    snapshot: FileDateSnapshot,
    preserve_mtime: bool = False,
    preserve_ctime: bool = False,
    preserve_atime: bool = False,
) -> None:
    """指定された設定に応じて更新日時（mtime）・作成日時（ctime）・アクセス日時（atime）を復元"""
    if not preserve_mtime and not preserve_ctime and not preserve_atime:
        return

    cur_stat = os.stat(file_path)
    target_atime_ns = snapshot.atime_ns if preserve_atime else cur_stat.st_atime_ns
    target_mtime_ns = snapshot.mtime_ns if preserve_mtime else cur_stat.st_mtime_ns

    if preserve_mtime or preserve_atime:
        os.utime(file_path, ns=(target_atime_ns, target_mtime_ns))

    if preserve_ctime and sys.platform == "win32":
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        handle = kernel32.CreateFileW(
            file_path,
            _FILE_WRITE_ATTRIBUTES,
            0,
            None,
            _OPEN_EXISTING,
            _FILE_FLAG_BACKUP_SEMANTICS,
            None,
        )
        if handle != _INVALID_HANDLE_VALUE:
            try:
                ctime_ft = _ns_to_filetime(snapshot.ctime_ns)
                atime_ft = _ns_to_filetime(target_atime_ns) if preserve_atime else None
                mtime_ft = _ns_to_filetime(target_mtime_ns) if preserve_mtime else None
                kernel32.SetFileTime(
                    handle,
                    ctypes.byref(ctime_ft),
                    ctypes.byref(atime_ft) if atime_ft else None,
                    ctypes.byref(mtime_ft) if mtime_ft else None,
                )
            finally:
                kernel32.CloseHandle(handle)
def enable_high_dpi_and_modern_window():
    """高DPIスケーリングを有効化（PerMonitorV2 優先）"""
    if sys.platform == "win32":
        # DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2 = HANDLE(-4)
        try:
            user32 = ctypes.windll.user32
            set_ctx = getattr(user32, "SetProcessDpiAwarenessContext", None)
            if set_ctx is not None:
                set_ctx.argtypes = [ctypes.c_void_p]
                set_ctx.restype = wintypes.BOOL
                if set_ctx(ctypes.c_void_p(-4)):
                    return
        except Exception:
            pass
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(2)
        except Exception:
            try:
                ctypes.windll.shcore.SetProcessDpiAwareness(1)
            except Exception:
                try:
                    ctypes.windll.user32.SetProcessDPIAware()
                except Exception:
                    pass

def apply_titlebar_color(win: tk.Misc, hex_color: str = "#ffffff"):
    """タイトルバーの色をアプリ背景と合わせる"""
    if sys.platform != "win32":
        return
    try:
        win.update_idletasks()
        hwnd = ctypes.windll.user32.GetParent(win.winfo_id())
        if not hwnd:
            hwnd = win.winfo_id()
        r = int(hex_color[1:3], 16)
        g = int(hex_color[3:5], 16)
        b = int(hex_color[5:7], 16)
        colorref = ctypes.c_int(r | (g << 8) | (b << 16))
        ctypes.windll.dwmapi.DwmSetWindowAttribute(
            hwnd, 35, ctypes.byref(colorref), ctypes.sizeof(colorref)
        )
    except Exception:
        pass

def _install_dropfiles_hook(
    widget: tk.Misc,
    kind: str,
    on_drop_callback,
    keepalive_refs: list,
) -> bool:
    """指定ウィジェットに WM_DROPFILES を登録し、PyGILState で安全にメインスレッドへ委譲する"""
    if sys.platform != "win32":
        return False
    try:
        widget.update_idletasks()
        hwnd = wintypes.HWND(widget.winfo_id())
        if not hwnd:
            return False

        shell32 = ctypes.windll.shell32
        user32 = ctypes.windll.user32
        pyapi = ctypes.pythonapi

        pyapi.PyGILState_Ensure.argtypes = []
        pyapi.PyGILState_Ensure.restype = ctypes.c_int
        pyapi.PyGILState_Release.argtypes = [ctypes.c_int]
        pyapi.PyGILState_Release.restype = None

        shell32.DragQueryFileW.argtypes = [
            wintypes.HANDLE,
            ctypes.c_uint,
            wintypes.LPWSTR,
            ctypes.c_uint,
        ]
        shell32.DragQueryFileW.restype = ctypes.c_uint
        shell32.DragFinish.argtypes = [wintypes.HANDLE]
        shell32.DragFinish.restype = None
        shell32.DragAcceptFiles.argtypes = [wintypes.HWND, wintypes.BOOL]
        shell32.DragAcceptFiles.restype = None

        set_wndproc = getattr(user32, "SetWindowLongPtrW", None) or user32.SetWindowLongW
        call_wndproc = getattr(user32, "CallWindowProcW", None) or user32.CallWindowProcW
        set_wndproc.argtypes = [wintypes.HWND, ctypes.c_int, ctypes.c_ssize_t]
        set_wndproc.restype = ctypes.c_ssize_t
        call_wndproc.argtypes = [
            ctypes.c_ssize_t,
            wintypes.HWND,
            ctypes.c_uint,
            wintypes.WPARAM,
            wintypes.LPARAM,
        ]
        call_wndproc.restype = ctypes.c_ssize_t

        shell32.DragAcceptFiles(hwnd, True)

        pending_drops: queue.Queue[int] = queue.Queue()
        prev_wndproc = {"ptr": 0}
        top_win = widget.winfo_toplevel()

        def _drain_pending_drops():
            while not pending_drops.empty():
                try:
                    raw_hdrop = pending_drops.get_nowait()
                except queue.Empty:
                    break

                hdrop = wintypes.HANDLE(raw_hdrop)
                dropped: list[str] = []
                try:
                    count = shell32.DragQueryFileW(hdrop, 0xFFFFFFFF, None, 0)
                    for idx in range(count):
                        buf_len = shell32.DragQueryFileW(hdrop, idx, None, 0)
                        if buf_len > 0:
                            buf = ctypes.create_unicode_buffer(buf_len + 1)
                            copied = shell32.DragQueryFileW(hdrop, idx, buf, buf_len + 1)
                            if copied > 0 and buf.value.strip():
                                dropped.append(os.path.normpath(buf.value.strip()))
                finally:
                    shell32.DragFinish(hdrop)

                if dropped and callable(on_drop_callback):
                    on_drop_callback(dropped, kind)

        def _wnd_proc(h_wnd, msg, w_param, l_param):
            gstate = pyapi.PyGILState_Ensure()
            try:
                if msg == _WM_DROPFILES:
                    try:
                        pending_drops.put_nowait(int(w_param))
                        top_win.after(1, _drain_pending_drops)
                    except Exception:
                        pass
                    return 0

                return call_wndproc(prev_wndproc["ptr"], h_wnd, msg, w_param, l_param)
            finally:
                pyapi.PyGILState_Release(gstate)

        c_proc = _WNDPROC(_wnd_proc)
        old_proc = set_wndproc(hwnd, _GWL_WNDPROC, ctypes.cast(c_proc, ctypes.c_void_p).value or 0)
        if not old_proc:
            return False
        prev_wndproc["ptr"] = old_proc
        keepalive_refs.append((c_proc, pending_drops))
        return True
    except Exception:
        return False


class AntiAliasedCornerCache:
    """スーパーサンプリングで滑らかな角丸パーツを生成・保持"""

    _cache: dict[tuple, dict[str, tk.PhotoImage]] = {}

    @staticmethod
    def _hex_to_rgb(hex_col: str) -> tuple[int, int, int]:
        h = hex_col.lstrip("#")
        return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)

    @staticmethod
    def _rgb_to_hex(rgb: tuple[float, float, float]) -> str:
        r = max(0, min(255, int(round(rgb[0]))))
        g = max(0, min(255, int(round(rgb[1]))))
        b = max(0, min(255, int(round(rgb[2]))))
        return f"#{r:02x}{g:02x}{b:02x}"

    @staticmethod
    def _interp_id(master: tk.Misc | None) -> int:
        target = master if master is not None else tk._default_root
        if target is not None:
            try:
                return id(target.tk)
            except Exception:
                return id(target)
        return 0

    @classmethod
    def _build_corners(
        cls,
        bg_outer: str,
        bg_inner: str,
        border_color: str,
        radius: int,
        border_width: float = 1.0,
        master: tk.Misc | None = None,
    ) -> dict[str, tk.PhotoImage]:
        r = max(2, int(radius))
        c_out = cls._hex_to_rgb(bg_outer)
        c_in = cls._hex_to_rgb(bg_inner)
        c_bd = cls._hex_to_rgb(border_color) if border_color else c_in

        img_kw = {"master": master} if master is not None else {}
        img_nw = tk.PhotoImage(width=r, height=r, **img_kw)
        img_ne = tk.PhotoImage(width=r, height=r, **img_kw)
        img_sw = tk.PhotoImage(width=r, height=r, **img_kw)
        img_se = tk.PhotoImage(width=r, height=r, **img_kw)

        sub_offsets = [(i + 0.5) / 8.0 for i in range(8)]
        effective_bw = min(float(r) - 0.5, max(0.0, float(border_width)))
        outer_r = float(r)
        inner_r = max(0.0, outer_r - effective_bw)

        for y in range(r):
            row_nw = []
            row_ne = []
            row_sw = []
            row_se = []
            for x in range(r):
                acc_r = 0.0
                acc_g = 0.0
                acc_b = 0.0
                for sy in sub_offsets:
                    dy = outer_r - (float(y) + sy)
                    for sx in sub_offsets:
                        dx = outer_r - (float(x) + sx)
                        dist = math.hypot(dx, dy)
                        if dist <= inner_r:
                            sr, sg, sb = c_in
                        elif dist <= outer_r and border_width > 0:
                            sr, sg, sb = c_bd
                        else:
                            sr, sg, sb = c_out
                        acc_r += sr
                        acc_g += sg
                        acc_b += sb

                hex_px = cls._rgb_to_hex((acc_r / 64.0, acc_g / 64.0, acc_b / 64.0))
                row_nw.append(hex_px)
                row_ne.insert(0, hex_px)
                row_sw.append(hex_px)
                row_se.insert(0, hex_px)

            img_nw.put("{" + " ".join(row_nw) + "}", to=(0, y))
            img_ne.put("{" + " ".join(row_ne) + "}", to=(0, y))
            img_sw.put("{" + " ".join(row_sw) + "}", to=(0, r - 1 - y))
            img_se.put("{" + " ".join(row_se) + "}", to=(0, r - 1 - y))

        return {"nw": img_nw, "ne": img_ne, "sw": img_sw, "se": img_se}

    @classmethod
    def get_corners(
        cls,
        bg_outer: str,
        bg_inner: str,
        border_color: str,
        radius: int,
        border_width: float = 1.0,
        master: tk.Misc | None = None,
    ) -> dict[str, tk.PhotoImage]:
        iid = cls._interp_id(master)
        key = (iid, bg_outer, bg_inner, border_color, radius, round(border_width, 2))
        if key in cls._cache:
            return cls._cache[key]

        result = cls._build_corners(
            bg_outer, bg_inner, border_color, radius, border_width=border_width, master=master
        )
        cls._cache[key] = result
        return result

    @classmethod
    def rebuild_corners(
        cls,
        bg_outer: str,
        bg_inner: str,
        border_color: str,
        radius: int,
        border_width: float = 1.0,
        master: tk.Misc | None = None,
    ) -> dict[str, tk.PhotoImage]:
        iid = cls._interp_id(master)
        key = (iid, bg_outer, bg_inner, border_color, radius, round(border_width, 2))
        result = cls._build_corners(
            bg_outer, bg_inner, border_color, radius, border_width=border_width, master=master
        )
        cls._cache[key] = result
        return result

def draw_smooth_rounded_box(
    canvas: tk.Canvas,
    width: int,
    height: int,
    radius: int,
    bg_outer: str,
    bg_inner: str,
    border_color: str,
    border_width: int = 1,
    tag: str = "rbox",
):
    """四隅の角丸画像と直線を組み合わせて角丸ボックスを描画（四隅の欠けを防止）"""
    canvas.delete(tag)
    if width <= 2 or height <= 2:
        return

    r = max(2, min(int(radius), width // 2, height // 2))
    bw = max(0, int(border_width))
    bd = border_color if (border_color and bw > 0) else bg_inner
    corners = AntiAliasedCornerCache.get_corners(
        bg_outer, bg_inner, bd, r, border_width=float(bw), master=canvas
    )

    canvas.create_rectangle(0, 0, width, height, fill=bg_outer, outline="", width=0, tags=tag)

    if bw > 0 and border_color:
        canvas.create_rectangle(r, 0, width - r, bw, fill=bd, outline="", width=0, tags=tag)
        canvas.create_rectangle(
            r, height - bw, width - r, height, fill=bd, outline="", width=0, tags=tag
        )
        canvas.create_rectangle(0, r, bw, height - r, fill=bd, outline="", width=0, tags=tag)
        canvas.create_rectangle(
            width - bw, r, width, height - r, fill=bd, outline="", width=0, tags=tag
        )

    canvas.create_rectangle(
        r, bw, width - r, height - bw, fill=bg_inner, outline="", width=0, tags=tag
    )
    canvas.create_rectangle(
        bw, r, r, height - r, fill=bg_inner, outline="", width=0, tags=tag
    )
    canvas.create_rectangle(
        width - r, r, width - bw, height - r, fill=bg_inner, outline="", width=0, tags=tag
    )

    try:
        id_nw = canvas.create_image(0, 0, image=corners["nw"], anchor="nw", tags=tag)
        id_ne = canvas.create_image(width - r, 0, image=corners["ne"], anchor="nw", tags=tag)
        id_sw = canvas.create_image(0, height - r, image=corners["sw"], anchor="nw", tags=tag)
        id_se = canvas.create_image(width - r, height - r, image=corners["se"], anchor="nw", tags=tag)
    except tk.TclError:
        corners = AntiAliasedCornerCache.rebuild_corners(
            bg_outer, bg_inner, bd, r, border_width=float(bw), master=canvas
        )
        id_nw = canvas.create_image(0, 0, image=corners["nw"], anchor="nw", tags=tag)
        id_ne = canvas.create_image(width - r, 0, image=corners["ne"], anchor="nw", tags=tag)
        id_sw = canvas.create_image(0, height - r, image=corners["sw"], anchor="nw", tags=tag)
        id_se = canvas.create_image(width - r, height - r, image=corners["se"], anchor="nw", tags=tag)

    for corner_id in (id_nw, id_ne, id_sw, id_se):
        canvas.tag_raise(corner_id)


class ModernScrollbar(tk.Canvas):
    """矢印ボタンのないピル型スクロールバー"""

    def __init__(
        self,
        parent: tk.Widget,
        orient: str = tk.VERTICAL,
        command=None,
        bg_track: str = "#f8fafc",
        thumb_color: str = "#cbd5e1",
        thumb_hover: str = "#94a3b8",
        thumb_active: str = "#64748b",
        thickness: int = 10,
        always_show: bool = False,
    ):
        self.orient = orient
        self.command = command
        self.bg_track = bg_track
        self.thumb_color = thumb_color
        self.thumb_hover = thumb_hover
        self.thumb_active = thumb_active
        self.thickness = thickness
        self.always_show = bool(always_show)

        init_cfg = (
            {"width": thickness} if orient == tk.VERTICAL else {"height": thickness}
        )
        super().__init__(
            parent,
            bg=bg_track,
            highlightthickness=0,
            bd=0,
            **init_cfg,
        )

        self.first = 0.0
        self.last = 1.0
        self.hovered = False
        self.dragging = False
        self.drag_start_px = 0
        self.drag_start_first = 0.0

        self.bind("<Configure>", lambda e: self._redraw())
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonPress-1>", self._on_press)
        self.bind("<B1-Motion>", self._on_drag)
        self.bind("<ButtonRelease-1>", self._on_release)

    def _show_in_grid(self):
        if self.orient == tk.VERTICAL:
            self.grid(row=0, column=1, sticky="ns")
        else:
            self.grid(row=1, column=0, sticky="ew")
        try:
            self.update_idletasks()
        except tk.TclError:
            pass

    def set(self, first, last):
        self.first = max(0.0, min(1.0, float(first)))
        self.last = max(0.0, min(1.0, float(last)))
        mgr = self.winfo_manager()
        if mgr in ("grid", ""):
            if not self.always_show and (self.last - self.first >= 0.999):
                if mgr == "grid":
                    self.grid_remove()
            else:
                self._show_in_grid()
        self._redraw()

    def _on_enter(self, _):
        self.hovered = True
        self._redraw()

    def _on_leave(self, _):
        self.hovered = False
        if not self.dragging:
            self._redraw()

    def _get_thumb_bounds(self) -> tuple[int, int, int]:
        track_len = (
            self.winfo_height() if self.orient == tk.VERTICAL else self.winfo_width()
        )
        if track_len <= 8:
            return track_len, 0, track_len

        pad = 2
        usable = max(1, track_len - pad * 2)
        span = max(0.0, min(1.0, self.last - self.first))
        if span >= 0.999:
            return track_len, pad, track_len - pad

        min_thumb = 26
        thumb_len = max(min_thumb, int(round(usable * span)))
        thumb_len = min(usable, thumb_len)
        max_offset = max(0, usable - thumb_len)
        ratio = self.first / max(1e-6, (1.0 - span))
        start_px = pad + int(round(max_offset * ratio))
        return track_len, start_px, start_px + thumb_len

    def _on_press(self, event):
        if self.last - self.first >= 0.999 or not callable(self.command):
            return
        pos = event.y if self.orient == tk.VERTICAL else event.x
        _, t_start, t_end = self._get_thumb_bounds()
        if t_start <= pos <= t_end:
            self.dragging = True
            self.drag_start_px = pos
            self.drag_start_first = self.first
            self._redraw()
        else:
            direction = -1 if pos < t_start else 1
            self.command("scroll", direction, "pages")

    def _on_drag(self, event):
        if not self.dragging or not callable(self.command):
            return
        pos = event.y if self.orient == tk.VERTICAL else event.x
        track_len, t_start, t_end = self._get_thumb_bounds()
        usable = max(1, track_len - 4)
        thumb_len = max(1, t_end - t_start)
        movable = max(1, usable - thumb_len)
        span = self.last - self.first

        delta_px = pos - self.drag_start_px
        new_first = self.drag_start_first + (delta_px / movable) * (1.0 - span)
        new_first = max(0.0, min(1.0 - span, new_first))
        self.command("moveto", new_first)

    def _on_release(self, _):
        if self.dragging:
            self.dragging = False
            self._redraw()

    def _redraw(self):
        self.delete("all")
        w = self.winfo_width()
        h = self.winfo_height()
        if w <= 2 or h <= 2:
            return

        if self.last - self.first >= 0.999:
            return

        color = (
            self.thumb_active
            if self.dragging
            else (self.thumb_hover if self.hovered else self.thumb_color)
        )

        _, t_start, t_end = self._get_thumb_bounds()
        inset = 2 if (self.hovered or self.dragging) else 3

        if self.orient == tk.VERTICAL:
            bw = max(4, w - inset * 2)
            bh = max(8, t_end - t_start)
            r = bw // 2
            corners = AntiAliasedCornerCache.get_corners(
                self.bg_track, color, color, r, border_width=0.0, master=self
            )
            x1 = inset
            x2 = x1 + bw
            y1 = t_start
            y2 = y1 + bh
            self.create_rectangle(x1, y1 + r, x2, y2 - r, fill=color, outline="", width=0)
            self.create_rectangle(x1 + r, y1, x2 - r, y2, fill=color, outline="", width=0)
            self.create_image(x1, y1, image=corners["nw"], anchor="nw")
            self.create_image(x2 - r, y1, image=corners["ne"], anchor="nw")
            self.create_image(x1, y2 - r, image=corners["sw"], anchor="nw")
            self.create_image(x2 - r, y2 - r, image=corners["se"], anchor="nw")
        else:
            bh = max(4, h - inset * 2)
            bw = max(8, t_end - t_start)
            r = bh // 2
            corners = AntiAliasedCornerCache.get_corners(
                self.bg_track, color, color, r, border_width=0.0, master=self
            )
            x1 = t_start
            x2 = x1 + bw
            y1 = inset
            y2 = y1 + bh
            self.create_rectangle(x1 + r, y1, x2 - r, y2, fill=color, outline="", width=0)
            self.create_rectangle(x1, y1 + r, x2, y2 - r, fill=color, outline="", width=0)
            self.create_image(x1, y1, image=corners["nw"], anchor="nw")
            self.create_image(x2 - r, y1, image=corners["ne"], anchor="nw")
            self.create_image(x1, y2 - r, image=corners["sw"], anchor="nw")
            self.create_image(x2 - r, y2 - r, image=corners["se"], anchor="nw")


class RoundedCard(tk.Canvas):
    """角丸カードコンテナ"""

    def __init__(
        self,
        parent: tk.Widget,
        bg_outer: str,
        bg_card: str = "#ffffff",
        border_color: str = "#e2e8f0",
        radius: int = 10,
        padding: int = 1,
        **kwargs,
    ):
        super().__init__(
            parent,
            bg=bg_outer,
            highlightthickness=0,
            bd=0,
            **kwargs,
        )
        self.bg_outer = bg_outer
        self.bg_card = bg_card
        self.border_color = border_color
        self.radius = radius
        self.padding = padding

        self.inner = tk.Frame(self, bg=bg_card)
        self._win_id = self.create_window(
            padding + 1, padding + 1, window=self.inner, anchor="nw"
        )
        self.bind("<Configure>", self._on_resize)

    def _on_resize(self, event):
        w = event.width
        h = event.height
        if w <= 2 or h <= 2:
            return
        draw_smooth_rounded_box(
            self,
            width=w,
            height=h,
            radius=self.radius,
            bg_outer=self.bg_outer,
            bg_inner=self.bg_card,
            border_color=self.border_color,
            border_width=1,
            tag="card_bg",
        )
        r = max(2, min(int(self.radius), w // 2, h // 2))
        inset_x = max(self.padding + 1, min(r, w // 4))
        inset_y = max(self.padding + 1, min(r // 2 + 1, h // 4))
        fit_w = max(1, w - inset_x * 2)
        fit_h = max(1, h - inset_y * 2)
        self.coords(self._win_id, inset_x, inset_y)
        self.itemconfigure(self._win_id, width=fit_w, height=fit_h)
        self.tag_lower(self._win_id)
        self.tag_lower("card_bg", self._win_id)


class RoundedField(tk.Canvas):
    """フォーカス時に枠線が強調される角丸入力コンテナ"""

    def __init__(
        self,
        parent: tk.Widget,
        bg_outer: str,
        bg_field: str = "#f8fafc",
        border_color: str = "#cbd5e1",
        focus_color: str = "#2563eb",
        radius: int = 8,
        height: int | None = 32,
        pad_x: int = 6,
        pad_y: int = 3,
    ):
        init_kwargs = {"height": height} if height is not None else {}
        super().__init__(
            parent,
            bg=bg_outer,
            highlightthickness=0,
            bd=0,
            **init_kwargs,
        )
        self.bg_outer = bg_outer
        self.bg_field = bg_field
        self.border_color = border_color
        self.focus_color = focus_color
        self.radius = radius
        self.pad_x = pad_x
        self.pad_y = pad_y
        self.is_focused = False

        self.inner = tk.Frame(self, bg=bg_field)
        self._win_id = self.create_window(pad_x, pad_y, window=self.inner, anchor="nw")
        self.bind("<Configure>", self._redraw)

    def set_focus(self, focused: bool):
        if self.is_focused != focused:
            self.is_focused = focused
        self.update_idletasks()
        self._redraw()

    def set_field_bg(self, bg_field: str):
        self.bg_field = bg_field
        self.inner.configure(bg=bg_field)
        self._redraw()

    def _redraw(self, _event=None):
        w = self.winfo_width()
        h = self.winfo_height()
        if w <= 4 or h <= 4:
            return
        outline = self.focus_color if self.is_focused else self.border_color
        bw = 2 if self.is_focused else 1
        draw_smooth_rounded_box(
            self,
            width=w,
            height=h,
            radius=self.radius,
            bg_outer=self.bg_outer,
            bg_inner=self.bg_field,
            border_color=outline,
            border_width=bw,
            tag="field_bg",
        )
        r = max(2, min(int(self.radius), w // 2, h // 2))
        inset_x = max(self.pad_x, bw + 1, min(r, w // 4))
        inset_y = max(self.pad_y, bw + 1, min(r // 2 + 1, h // 4))
        fit_w = max(1, w - inset_x * 2)
        fit_h = max(1, h - inset_y * 2)
        self.coords(self._win_id, inset_x, inset_y)
        self.itemconfigure(self._win_id, width=fit_w, height=fit_h)
        self.tag_lower(self._win_id)
        self.tag_lower("field_bg", self._win_id)


class RoundedButton(tk.Canvas):
    """角丸ボタン"""

    def __init__(
        self,
        parent: tk.Widget,
        text: str,
        command,
        bg_outer: str,
        variant: str = "secondary",
        width: int = 96,
        height: int = 30,
        radius: int = 8,
        font=("Meiryo UI", 9),
    ):
        super().__init__(
            parent,
            width=width,
            height=height,
            bg=bg_outer,
            highlightthickness=0,
            bd=0,
            cursor="hand2",
        )
        self.bg_outer = bg_outer
        self.text = text
        self.command = command
        self.radius = radius
        self.font = font
        self.state = tk.NORMAL
        self.hovered = False
        self.pressed = False

        if variant == "primary":
            self.colors = {
                "bg": "#2563eb",
                "hover": "#1d4ed8",
                "press": "#1e40af",
                "fg": "#ffffff",
                "border": "#2563eb",
                "disabled_bg": "#93c5fd",
                "disabled_fg": "#eff6ff",
                "disabled_border": "#93c5fd",
            }
        elif variant == "success":
            self.colors = {
                "bg": "#059669",
                "hover": "#047857",
                "press": "#065f46",
                "fg": "#ffffff",
                "border": "#059669",
                "disabled_bg": "#6ee7b7",
                "disabled_fg": "#ecfdf5",
                "disabled_border": "#6ee7b7",
            }
        elif variant == "subtle":
            self.colors = {
                "bg": "#f1f5f9",
                "hover": "#e2e8f0",
                "press": "#cbd5e1",
                "fg": "#334155",
                "border": "#e2e8f0",
                "disabled_bg": "#f8fafc",
                "disabled_fg": "#94a3b8",
                "disabled_border": "#e2e8f0",
            }
        else:
            self.colors = {
                "bg": "#ffffff",
                "hover": "#f1f5f9",
                "press": "#e2e8f0",
                "fg": "#1e293b",
                "border": "#cbd5e1",
                "disabled_bg": "#f8fafc",
                "disabled_fg": "#94a3b8",
                "disabled_border": "#e2e8f0",
            }

        self.bind("<Configure>", self._redraw)
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonPress-1>", self._on_press)
        self.bind("<ButtonRelease-1>", self._on_release)

    def set_state(self, state: str):
        self.state = state
        self.configure(cursor="hand2" if state == tk.NORMAL else "arrow")
        self._redraw()

    def set_text(self, text: str):
        self.text = text
        self._redraw()

    def _on_enter(self, _):
        if self.state == tk.NORMAL:
            self.hovered = True
            self._redraw()

    def _on_leave(self, _):
        self.hovered = False
        self.pressed = False
        self._redraw()

    def _on_press(self, _):
        if self.state == tk.NORMAL:
            self.pressed = True
            self._redraw()

    def _on_release(self, event):
        was_pressed = self.pressed
        self.pressed = False
        self._redraw()
        if (
            was_pressed
            and self.state == tk.NORMAL
            and 0 <= event.x <= self.winfo_width()
            and 0 <= event.y <= self.winfo_height()
        ):
            if callable(self.command):
                self.command()

    def _redraw(self, _event=None):
        w = self.winfo_width()
        h = self.winfo_height()
        if w <= 4 or h <= 4:
            return
        self.delete("all")

        if self.state != tk.NORMAL:
            bg = self.colors["disabled_bg"]
            fg = self.colors["disabled_fg"]
            bd = self.colors["disabled_border"]
        elif self.pressed:
            bg = self.colors["press"]
            fg = self.colors["fg"]
            bd = self.colors["border"]
        elif self.hovered:
            bg = self.colors["hover"]
            fg = self.colors["fg"]
            bd = self.colors["border"]
        else:
            bg = self.colors["bg"]
            fg = self.colors["fg"]
            bd = self.colors["border"]

        bw = 0 if bg == bd else 1
        draw_smooth_rounded_box(
            self,
            width=w,
            height=h,
            radius=self.radius,
            bg_outer=self.bg_outer,
            bg_inner=bg,
            border_color=bd,
            border_width=bw,
            tag="btn_bg",
        )
        self.create_text(
            w / 2.0,
            h / 2.0,
            text=self.text,
            fill=fg,
            font=self.font,
        )


class ModernCheckbutton(tk.Canvas):
    """角丸チェックボックス付きのトグルラベル（無効化・グレーアウト対応）"""

    def __init__(
        self,
        parent: tk.Widget,
        text: str,
        variable: tk.BooleanVar,
        bg_outer: str = "#ffffff",
        command=None,
        font=("Meiryo UI", 9),
        enabled: bool = True,
        width: int | None = None,
    ):
        init_kw = {"width": width} if width is not None else {}
        super().__init__(
            parent,
            height=24,
            bg=bg_outer,
            highlightthickness=0,
            bd=0,
            cursor="hand2" if enabled else "arrow",
            **init_kw,
        )
        self.text = text
        self.variable = variable
        self.bg_outer = bg_outer
        self.command = command
        self.font = font
        self.enabled = bool(enabled)
        self.hovered = False

        self.bind("<Configure>", lambda e: self._redraw())
        self.bind("<Enter>", self._on_enter)
        self.bind("<Leave>", self._on_leave)
        self.bind("<ButtonRelease-1>", self._on_click)
        self.variable.trace_add("write", lambda *_: self._redraw())

    def set_enabled(self, enabled: bool):
        self.enabled = bool(enabled)
        if not self.enabled:
            self.hovered = False
        self.configure(cursor="hand2" if self.enabled else "arrow")
        self._redraw()

    def _on_enter(self, _):
        if self.enabled:
            self.hovered = True
            self._redraw()

    def _on_leave(self, _):
        self.hovered = False
        self._redraw()

    def _on_click(self, _):
        if not self.enabled:
            return
        self.variable.set(not self.variable.get())
        if callable(self.command):
            self.command()

    def _redraw(self):
        self.delete("all")
        h = self.winfo_height()
        if h <= 4:
            return
        box_size = 17
        y1 = (h - box_size) // 2
        x1 = 2
        checked = self.variable.get()
        r = 5
        x2 = x1 + box_size
        y2 = y1 + box_size

        if not self.enabled:
            fill = "#e2e8f0" if checked else "#f8fafc"
            bd = "#cbd5e1"
            bw = 0 if checked else 1
            check_fg = "#94a3b8"
            text_fg = "#94a3b8"
        elif checked:
            fill = "#1d4ed8" if self.hovered else "#2563eb"
            bd = fill
            bw = 0
            check_fg = "#ffffff"
            text_fg = "#0f172a"
        else:
            fill = "#f1f5f9" if self.hovered else "#ffffff"
            bd = "#2563eb" if self.hovered else "#94a3b8"
            bw = 1
            check_fg = "#ffffff"
            text_fg = "#0f172a"

        corners = AntiAliasedCornerCache.get_corners(
            self.bg_outer, fill, bd, r, border_width=float(bw), master=self
        )

        self.create_rectangle(x1 + r, y1 + bw, x2 - r, y2 - bw, fill=fill, outline="", width=0)
        self.create_rectangle(x1 + bw, y1 + r, x1 + r, y2 - r, fill=fill, outline="", width=0)
        self.create_rectangle(x2 - r, y1 + r, x2 - bw, y2 - r, fill=fill, outline="", width=0)
        if bw > 0:
            self.create_rectangle(x1 + r, y1, x2 - r, y1 + bw, fill=bd, outline="", width=0)
            self.create_rectangle(x1 + r, y2 - bw, x2 - r, y2, fill=bd, outline="", width=0)
            self.create_rectangle(x1, y1 + r, x1 + bw, y2 - r, fill=bd, outline="", width=0)
            self.create_rectangle(x2 - bw, y1 + r, x2, y2 - r, fill=bd, outline="", width=0)

        self.create_image(x1, y1, image=corners["nw"], anchor="nw")
        self.create_image(x2 - r, y1, image=corners["ne"], anchor="nw")
        self.create_image(x1, y2 - r, image=corners["sw"], anchor="nw")
        self.create_image(x2 - r, y2 - r, image=corners["se"], anchor="nw")

        if checked:
            self.create_line(
                x1 + 4,
                y1 + 9,
                x1 + 7,
                y1 + 12,
                x1 + 13,
                y1 + 5,
                fill=check_fg,
                width=2.0,
                capstyle=tk.ROUND,
                joinstyle=tk.ROUND,
            )

        self.create_text(
            x2 + 8,
            h / 2.0,
            text=self.text,
            anchor="w",
            fill=text_fg,
            font=self.font,
        )

class ModernPopupMenu(tk.Toplevel):
    """角丸枠・サブメニュー展開対応ポップアップメニュー"""

    _active_root_menu: "ModernPopupMenu | None" = None
    _global_bind_installed = False

    def __init__(
        self,
        master: tk.Misc,
        items: list[dict],
        on_close=None,
        min_width: int = 260,
        bg_outer: str = "#f3f5f9",
        bg_card: str = "#ffffff",
        hover_bg: str = "#eff6ff",
        hover_fg: str = "#2563eb",
        text_fg: str = "#1e293b",
        disabled_fg: str = "#94a3b8",
        sub_fg: str = "#94a3b8",
        border_color: str = "#cbd5e1",
        is_submenu: bool = False,
    ):
        super().__init__(master)
        self.withdraw()
        self.overrideredirect(True)
        self.configure(bg=bg_outer)
        self.attributes("-topmost", True)

        self.on_close = on_close
        self.bg_outer = bg_outer
        self.bg_card = bg_card
        self.hover_bg = hover_bg
        self.hover_fg = hover_fg
        self.text_fg = text_fg
        self.disabled_fg = disabled_fg
        self.sub_fg = sub_fg
        self.border_color = border_color
        self.is_submenu = is_submenu

        self._closed = False
        self._open_serial: int | None = None
        self.child_submenu: ModernPopupMenu | None = None
        self._sub_after_id: str | None = None

        font_label = tkfont.Font(family="Meiryo UI", size=9, weight="normal")
        font_label_bold = tkfont.Font(family="Meiryo UI", size=9, weight="bold")
        font_accel = tkfont.Font(family="Consolas", size=8, weight="bold")

        # 実際のフォント幅を実測し、余裕のあるメニュー幅を算出
        max_row_w = 0
        for it in items:
            if it.get("type") == "separator":
                continue
            lbl = str(it.get("label", ""))
            acc = MultiTextReplacerApp._normalize_shortcut_label(
                str(it.get("accelerator", ""))
            )
            has_check_slot = (
                bool(it.get("selected", False))
                or it.get("type") == "checkbutton"
                or it.get("variable") is not None
            )
            has_sub = it.get("submenu") is not None

            left_x = 26 if has_check_slot else 12
            f_lbl = font_label_bold if bool(it.get("selected", False)) else font_label
            lbl_w = int(math.ceil(f_lbl.measure(lbl) * 1.12))
            accel_w = int(math.ceil(font_accel.measure(acc) * 1.15)) if acc else 0
            sub_w = int(math.ceil(font_label.measure("▸") * 1.15)) if has_sub else 0
            right_reserve = max(accel_w, sub_w)

            gap_w = 32 if (right_reserve > 0 and lbl_w > 0) else 14
            row_needed_w = left_x + lbl_w + gap_w + right_reserve + 20
            if row_needed_w > max_row_w:
                max_row_w = row_needed_w

        row_inner_w = max(min_width - 28, max_row_w)
        # RoundedCard の角丸インセット(radius=10)と body のパディング(padx=6*2, border=2)を考慮
        card_inset_total = 22
        menu_w = row_inner_w + card_inset_total

        self.card = RoundedCard(
            self,
            bg_outer=bg_outer,
            bg_card=bg_card,
            border_color=border_color,
            radius=10,
            padding=1,
            width=menu_w,
        )
        self.card.pack(fill=tk.BOTH, expand=True)

        body = tk.Frame(self.card.inner, bg=bg_card, padx=5, pady=5)
        body.pack(fill=tk.BOTH, expand=True)

        total_h = 22
        for it in items:
            itype = it.get("type", "command")
            if itype == "separator":
                sep_wrap = tk.Frame(body, bg=bg_card, height=9)
                sep_wrap.pack(fill=tk.X)
                sep_wrap.pack_propagate(False)
                tk.Frame(sep_wrap, height=1, bg="#e2e8f0").pack(
                    fill=tk.X, padx=6, pady=4
                )
                total_h += 9
                continue

            row_h = 29
            row_canvas = tk.Canvas(
                body,
                width=row_inner_w,
                height=row_h,
                bg=bg_card,
                highlightthickness=0,
                bd=0,
                cursor="arrow" if it.get("disabled") else "hand2",
            )
            row_canvas.pack(fill=tk.X, expand=True, pady=1)
            total_h += row_h + 2

            self._setup_menu_row(row_canvas, it, row_inner_w, row_h)

        self.card.configure(width=menu_w, height=total_h)
        self.geometry(f"{menu_w}x{total_h}")
        self.update_idletasks()

    def _setup_menu_row(self, canvas: tk.Canvas, item: dict, w: int, h: int):
        label = str(item.get("label", ""))
        accel = MultiTextReplacerApp._normalize_shortcut_label(str(item.get("accelerator", "")))
        itype = item.get("type", "command")
        disabled = bool(item.get("disabled", False))
        selected_mark = bool(item.get("selected", False))
        var: tk.BooleanVar | None = item.get("variable")
        submenu_items: list[dict] | None = item.get("submenu")
        cmd = item.get("command")

        def render(hovered: bool):
            canvas.delete("all")
            cur_w = max(w, canvas.winfo_width())
            active_hover = hovered and not disabled
            if active_hover:
                draw_smooth_rounded_box(
                    canvas,
                    width=cur_w,
                    height=h,
                    radius=7,
                    bg_outer=self.bg_card,
                    bg_inner=self.hover_bg,
                    border_color=self.hover_bg,
                    border_width=0,
                )

            if disabled:
                fg = self.disabled_fg
                acc_fg = self.disabled_fg
            elif active_hover:
                fg = self.hover_fg
                acc_fg = self.hover_fg
            else:
                fg = self.text_fg
                acc_fg = self.sub_fg

            is_checked = selected_mark or (
                itype == "checkbutton" and var is not None and var.get()
            )
            if is_checked:
                canvas.create_line(
                    10,
                    h / 2.0,
                    13,
                    h / 2.0 + 3,
                    19,
                    h / 2.0 - 4,
                    fill="#2563eb" if not disabled else self.disabled_fg,
                    width=2.0,
                    capstyle=tk.ROUND,
                    joinstyle=tk.ROUND,
                )

            text_x = 26 if (itype == "checkbutton" or selected_mark) else 12
            canvas.create_text(
                text_x,
                h / 2.0,
                text=label,
                anchor="w",
                fill=fg,
                font=("Meiryo UI", 9, "bold" if selected_mark else "normal"),
            )

            if submenu_items is not None:
                canvas.create_text(
                    cur_w - 14,
                    h / 2.0,
                    text="▸",
                    anchor="e",
                    fill=acc_fg,
                    font=("Meiryo UI", 9),
                )
            elif accel:
                canvas.create_text(
                    cur_w - 14,
                    h / 2.0,
                    text=accel,
                    anchor="e",
                    fill=acc_fg,
                    font=("Consolas", 8, "bold"),
                )

        render(False)

        def on_enter(_e):
            render(True)
            if self._sub_after_id is not None:
                self.after_cancel(self._sub_after_id)
                self._sub_after_id = None

            if submenu_items is not None and not disabled:
                self._sub_after_id = self.after(
                    140, lambda: self._open_child_submenu(canvas, submenu_items)
                )
            else:
                self._close_child_submenu()

        def on_leave(_e):
            render(False)
            if self._sub_after_id is not None:
                self.after_cancel(self._sub_after_id)
                self._sub_after_id = None

        def on_click(_e):
            if disabled:
                return
            if submenu_items is not None:
                self._open_child_submenu(canvas, submenu_items)
                return
            ModernPopupMenu.close_all_active()
            if itype == "checkbutton" and var is not None:
                var.set(not var.get())
            if callable(cmd):
                self.master.after(10, cmd)

        canvas.bind("<Enter>", on_enter)
        canvas.bind("<Leave>", on_leave)
        canvas.bind("<ButtonRelease-1>", on_click)

    def _open_child_submenu(self, row_canvas: tk.Canvas, sub_items: list[dict]):
        self._close_child_submenu()
        if self._closed:
            return
        self.child_submenu = ModernPopupMenu(
            self.master,
            items=sub_items,
            min_width=220,
            bg_outer=self.bg_outer,
            bg_card=self.bg_card,
            is_submenu=True,
        )
        sx = row_canvas.winfo_rootx() + row_canvas.winfo_width() + 2
        sy = row_canvas.winfo_rooty() - 4
        self.child_submenu.show_at(sx, sy, parent_menu=self)

    def _close_child_submenu(self):
        if self.child_submenu is not None:
            sub = self.child_submenu
            self.child_submenu = None
            sub.close()

    def contains_widget(self, widget: tk.Misc) -> bool:
        try:
            top = widget.winfo_toplevel()
            if top == self:
                return True
            if self.child_submenu is not None:
                return self.child_submenu.contains_widget(widget)
        except Exception:
            pass
        return False

    def show_at(
        self,
        x: int,
        y: int,
        parent_menu: "ModernPopupMenu | None" = None,
        event_serial: int | None = None,
    ):
        if not self.is_submenu:
            ModernPopupMenu.close_all_active()
            ModernPopupMenu._active_root_menu = self
            self._open_serial = event_serial
            self._install_global_click_handler()

        self.update_idletasks()
        w = self.winfo_reqwidth()
        h = self.winfo_reqheight()
        scr_w = self.winfo_screenwidth()
        scr_h = self.winfo_screenheight()

        if x + w > scr_w - 8:
            if parent_menu is not None:
                x = max(8, parent_menu.winfo_rootx() - w - 2)
            else:
                x = max(8, scr_w - w - 8)
        if y + h > scr_h - 40:
            y = max(8, scr_h - h - 40)

        self.geometry(f"+{x}+{y}")
        self.deiconify()
        self.lift()
        if not self.is_submenu:
            self.focus_set()
        self.bind("<Escape>", lambda _e: ModernPopupMenu.close_all_active())

    def _install_global_click_handler(self):
        root_win = self.winfo_toplevel().master or self.winfo_toplevel()
        if getattr(root_win, "_mtr_popup_click_bound", False):
            return
        root_win._mtr_popup_click_bound = True

        def on_any_click(event):
            active = ModernPopupMenu._active_root_menu
            if active is None:
                return
            if (
                active._open_serial is not None
                and getattr(event, "serial", None) == active._open_serial
            ):
                return
            if active.contains_widget(event.widget):
                return
            ModernPopupMenu.close_all_active()

        root_win.bind_all("<ButtonPress-1>", on_any_click, add="+")

    @classmethod
    def close_all_active(cls):
        if cls._active_root_menu is not None:
            m = cls._active_root_menu
            cls._active_root_menu = None
            m.close()

    def close(self):
        if self._closed:
            return
        self._closed = True
        if ModernPopupMenu._active_root_menu is self:
            ModernPopupMenu._active_root_menu = None
        self._close_child_submenu()
        try:
            self.destroy()
        except tk.TclError:
            pass
        if callable(self.on_close):
            self.on_close()


class ModernMenuBar(tk.Frame):
    """ウィンドウ上部に配置するカスタムメニューバー"""

    def __init__(
        self,
        root: tk.Tk,
        menus: list[tuple[str, str, list[dict]]],
        on_before_open=None,
        bg_bar: str = "#ffffff",
        border_bottom: str = "#e2e8f0",
        popup_bg_outer: str = "#f3f5f9",
    ):
        super().__init__(root, bg=bg_bar, height=32)
        self.root = root
        self.bg_bar = bg_bar
        self.popup_bg_outer = popup_bg_outer
        self.on_before_open = on_before_open
        self.active_popup: ModernPopupMenu | None = None
        self.active_index: int | None = None
        self.buttons: list[tuple[tk.Canvas, str, list[dict]]] = []

        self.pack(side=tk.TOP, fill=tk.X)
        self.pack_propagate(False)

        inner = tk.Frame(self, bg=bg_bar)
        inner.pack(side=tk.LEFT, padx=10, pady=3)

        for idx, (title, accesskey, items) in enumerate(menus):
            btn_w = max(72, len(title) * 10 + 18)
            btn = tk.Canvas(
                inner,
                width=btn_w,
                height=25,
                bg=bg_bar,
                highlightthickness=0,
                bd=0,
                cursor="hand2",
            )
            btn.pack(side=tk.LEFT, padx=2)
            self.buttons.append((btn, title, items))
            self._draw_tab(idx, hovered=False, active=False)

            btn.bind("<Enter>", lambda _e, i=idx: self._on_tab_enter(i))
            btn.bind("<Leave>", lambda _e, i=idx: self._on_tab_leave(i))
            btn.bind("<ButtonPress-1>", lambda e, i=idx: self._on_tab_click(i, e))

            if accesskey:
                self.root.bind_all(
                    f"<Alt-{accesskey.lower()}>",
                    lambda e, i=idx: self._open_menu(i, e),
                    add="+",
                )

        tk.Frame(root, height=1, bg=border_bottom).pack(side=tk.TOP, fill=tk.X)
        self.root.bind("<Unmap>", lambda _e: self.close_popup(), add="+")

    def _draw_tab(self, idx: int, hovered: bool, active: bool):
        btn, title, _ = self.buttons[idx]
        w = int(btn.cget("width"))
        h = int(btn.cget("height"))
        btn.delete("all")

        if active:
            fill = "#eff6ff"
            fg = "#2563eb"
        elif hovered:
            fill = "#f1f5f9"
            fg = "#0f172a"
        else:
            fill = self.bg_bar
            fg = "#334155"

        if active or hovered:
            draw_smooth_rounded_box(
                btn,
                width=w,
                height=h,
                radius=6,
                bg_outer=self.bg_bar,
                bg_inner=fill,
                border_color=fill,
                border_width=0,
            )

        btn.create_text(
            w / 2.0,
            h / 2.0,
            text=title,
            fill=fg,
            font=("Meiryo UI", 9, "bold" if active else "normal"),
        )

    def _on_tab_enter(self, idx: int):
        if self.active_popup is not None and self.active_index != idx:
            self._open_menu(idx)
        elif self.active_index != idx:
            self._draw_tab(idx, hovered=True, active=False)

    def _on_tab_leave(self, idx: int):
        if self.active_index != idx:
            self._draw_tab(idx, hovered=False, active=False)

    def _on_tab_click(self, idx: int, event=None):
        if self.active_index == idx and self.active_popup is not None:
            self.close_popup()
        else:
            self._open_menu(idx, event)

    def _open_menu(self, idx: int, event=None):
        if callable(self.on_before_open):
            self.on_before_open()
        self.close_popup()
        btn, _, items = self.buttons[idx]
        self.active_index = idx
        self._draw_tab(idx, hovered=False, active=True)

        x = btn.winfo_rootx()
        y = btn.winfo_rooty() + btn.winfo_height() + 4

        self.active_popup = ModernPopupMenu(
            self.root,
            items=items,
            on_close=self._on_popup_closed,
            bg_outer=self.popup_bg_outer,
        )
        serial = getattr(event, "serial", None) if event is not None else None
        self.active_popup.show_at(x, y, event_serial=serial)

    def _on_popup_closed(self):
        prev = self.active_index
        self.active_popup = None
        self.active_index = None
        if prev is not None:
            self._draw_tab(prev, hovered=False, active=False)

    def close_popup(self):
        if self.active_popup is not None:
            popup = self.active_popup
            self.active_popup = None
            popup.close()
        ModernPopupMenu.close_all_active()


class ModernSelectBox(RoundedField):
    """ポップアップ選択ボックス（無効化・グレーアウト対応）"""

    def __init__(
        self,
        parent: tk.Widget,
        variable: tk.StringVar,
        values: list[str],
        on_change=None,
        bg_outer: str = "#ffffff",
        bg_field: str = "#f8fafc",
        height: int = 30,
        font=("Meiryo UI", 9),
        enabled: bool = True,
    ):
        init_bg = bg_field if enabled else "#f1f5f9"
        super().__init__(
            parent,
            bg_outer=bg_outer,
            bg_field=init_bg,
            radius=8,
            height=height,
            pad_x=8,
            pad_y=3,
        )
        self.base_bg_field = bg_field
        self.variable = variable
        self.values = list(values)
        self.on_change = on_change
        self.font = font
        self.enabled = bool(enabled)

        self.display_canvas = tk.Canvas(
            self.inner,
            bg=init_bg,
            highlightthickness=0,
            bd=0,
            cursor="hand2" if self.enabled else "arrow",
        )
        self.display_canvas.pack(fill=tk.BOTH, expand=True)
        self.display_canvas.bind("<Configure>", lambda _e: self._render_text())
        self.display_canvas.bind("<ButtonRelease-1>", self._open_dropdown)
        self.variable.trace_add("write", lambda *_: self._render_text())

    def set_enabled(self, enabled: bool):
        self.enabled = bool(enabled)
        target_bg = self.base_bg_field if self.enabled else "#f1f5f9"
        if not self.enabled:
            self.set_focus(False)
        self.set_field_bg(target_bg)
        self.display_canvas.configure(
            bg=target_bg,
            cursor="hand2" if self.enabled else "arrow",
        )
        self._render_text()

    def set_values(self, values: list[str]):
        self.values = list(values)

    def _render_text(self):
        c = self.display_canvas
        w = c.winfo_width()
        h = c.winfo_height()
        if w <= 4 or h <= 4:
            return
        c.delete("all")
        txt_color = "#0f172a" if self.enabled else "#94a3b8"
        arrow_color = "#64748b" if self.enabled else "#cbd5e1"
        c.create_text(
            2,
            h / 2.0,
            text=self.variable.get(),
            anchor="w",
            fill=txt_color,
            font=self.font,
        )
        c.create_text(
            w - 4,
            h / 2.0,
            text="▾",
            anchor="e",
            fill=arrow_color,
            font=("Meiryo UI", 9),
        )

    def _open_dropdown(self, event=None):
        if not self.enabled:
            return
        self.set_focus(True)
        current_val = self.variable.get()
        items = []
        for val in self.values:
            items.append(
                {
                    "label": val,
                    "selected": (val == current_val),
                    "command": lambda v=val: self._select_value(v),
                }
            )
        popup = ModernPopupMenu(
            self.winfo_toplevel(),
            items=items,
            min_width=max(160, self.winfo_width()),
            on_close=lambda: self.set_focus(False),
        )
        serial = getattr(event, "serial", None) if event is not None else None
        popup.show_at(
            self.winfo_rootx(),
            self.winfo_rooty() + self.winfo_height() + 3,
            event_serial=serial,
        )

    def _select_value(self, value: str):
        self.variable.set(value)
        if callable(self.on_change):
            self.on_change()


class ModernComboInput(RoundedField):
    """直接入力と履歴選択を兼ね備えた入力ボックス"""

    def __init__(
        self,
        parent: tk.Widget,
        variable: tk.StringVar,
        values: list[str] | None = None,
        on_change=None,
        bg_outer: str = "#ffffff",
        bg_field: str = "#f8fafc",
        height: int = 30,
        font=("Meiryo UI", 9),
    ):
        super().__init__(
            parent,
            bg_outer=bg_outer,
            bg_field=bg_field,
            radius=8,
            height=height,
            pad_x=8,
            pad_y=3,
        )
        self.variable = variable
        self.values = list(values) if values else []
        self.on_change = on_change

        self.entry = tk.Entry(
            self.inner,
            textvariable=variable,
            font=font,
            bg=bg_field,
            fg="#0f172a",
            insertbackground="#2563eb",
            selectbackground="#bfdbfe",
            selectforeground="#0f172a",
            bd=0,
            highlightthickness=0,
        )
        self.entry.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self.entry.bind("<FocusIn>", lambda _e: self.set_focus(True))
        self.entry.bind("<FocusOut>", lambda _e: self.set_focus(False))

        self.arrow_btn = tk.Canvas(
            self.inner,
            width=20,
            height=height - 6,
            bg=bg_field,
            highlightthickness=0,
            bd=0,
            cursor="hand2",
        )
        self.arrow_btn.pack(side=tk.RIGHT, padx=(2, 0))
        self._draw_arrow(False)

        self.arrow_btn.bind("<Enter>", lambda _e: self._draw_arrow(True))
        self.arrow_btn.bind("<Leave>", lambda _e: self._draw_arrow(False))
        self.arrow_btn.bind("<ButtonRelease-1>", self._open_history)

    def _draw_arrow(self, hovered: bool):
        c = self.arrow_btn
        w = int(c.cget("width"))
        h = int(c.cget("height"))
        c.delete("all")
        if hovered:
            draw_smooth_rounded_box(
                c,
                width=w,
                height=h,
                radius=5,
                bg_outer=self.bg_field,
                bg_inner="#e2e8f0",
                border_color="#e2e8f0",
                border_width=0,
            )
        c.create_text(
            w / 2.0,
            h / 2.0,
            text="▾",
            fill="#2563eb" if hovered else "#64748b",
            font=("Meiryo UI", 9),
        )

    def set_values(self, values: list[str]):
        self.values = list(values)

    def _open_history(self, event=None):
        self.set_focus(True)
        if not self.values:
            items = [{"label": "（履歴はまだありません）", "disabled": True}]
        else:
            current_val = self.variable.get()
            items = [
                {
                    "label": val,
                    "selected": (val == current_val),
                    "command": lambda v=val: self._pick_history(v),
                }
                for val in self.values
            ]
        popup = ModernPopupMenu(
            self.winfo_toplevel(),
            items=items,
            min_width=max(200, self.winfo_width()),
            on_close=lambda: self.set_focus(False),
        )
        serial = getattr(event, "serial", None) if event is not None else None
        popup.show_at(
            self.winfo_rootx(),
            self.winfo_rooty() + self.winfo_height() + 3,
            event_serial=serial,
        )

    def _pick_history(self, val: str):
        self.variable.set(val)
        self.entry.focus_set()
        self.entry.icursor(tk.END)
        if callable(self.on_change):
            self.on_change()


class ModernDialog(tk.Toplevel):
    """通知・確認用ダイアログ"""

    def __init__(
        self,
        parent: tk.Misc,
        title: str,
        message: str,
        kind: str = "info",
        confirm_text: str = "OK",
        cancel_text: str | None = None,
        confirm_variant: str = "primary",
        wraplength: int = 460,
    ):
        super().__init__(parent)
        self.withdraw()
        self.title(title)
        self.resizable(False, False)
        self.configure(bg="#ffffff")
        self.transient(parent.winfo_toplevel())
        self.grab_set()
        apply_titlebar_color(self, "#ffffff")

        self.result = False
        self.closed_by_x = False

        badge_map = {
            "info": ("i", "#eff6ff", "#2563eb"),
            "success": ("✓", "#ecfdf5", "#059669"),
            "warning": ("!", "#fffbeb", "#d97706"),
            "error": ("×", "#fef2f2", "#dc2626"),
            "question": ("?", "#eff6ff", "#2563eb"),
        }
        symbol, badge_bg, badge_fg = badge_map.get(kind, badge_map["info"])

        outer = tk.Frame(self, bg="#ffffff", padx=22, pady=18)
        outer.pack(fill=tk.BOTH, expand=True)

        top_row = tk.Frame(outer, bg="#ffffff")
        top_row.pack(fill=tk.BOTH, expand=True)

        badge = tk.Canvas(top_row, width=36, height=36, bg="#ffffff", highlightthickness=0, bd=0)
        badge.pack(side=tk.LEFT, anchor="n", padx=(0, 14))
        draw_smooth_rounded_box(
            badge,
            width=36,
            height=36,
            radius=18,
            bg_outer="#ffffff",
            bg_inner=badge_bg,
            border_color=badge_bg,
            border_width=0,
        )
        badge.create_text(
            18, 18, text=symbol, fill=badge_fg, font=("Meiryo UI", 13, "bold")
        )

        msg_lbl = tk.Label(
            top_row,
            text=message,
            justify=tk.LEFT,
            anchor="w",
            wraplength=wraplength,
            bg="#ffffff",
            fg="#0f172a",
            font=("Meiryo UI", 9),
        )
        msg_lbl.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        btn_row = tk.Frame(outer, bg="#ffffff")
        btn_row.pack(fill=tk.X, pady=(18, 0))

        cancel_btn_w = max(88, min(176, len(cancel_text or "") * 10 + 28))
        confirm_btn_w = max(88, min(176, len(confirm_text or "") * 10 + 28))

        if cancel_text:
            RoundedButton(
                btn_row,
                text=cancel_text,
                command=self._on_cancel,
                bg_outer="#ffffff",
                variant="secondary",
                width=cancel_btn_w,
                height=30,
                radius=8,
            ).pack(side=tk.RIGHT, padx=(8, 0))

        RoundedButton(
            btn_row,
            text=confirm_text,
            command=self._on_confirm,
            bg_outer="#ffffff",
            variant=confirm_variant,
            width=confirm_btn_w,
            height=30,
            radius=8,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT)

        self.bind("<Return>", lambda _e: self._on_confirm())
        self.bind("<Escape>", lambda _e: self._on_cancel() if cancel_text else self._on_confirm())
        self.protocol("WM_DELETE_WINDOW", self._on_close_x)

        self.update_idletasks()
        p_win = parent.winfo_toplevel()
        px = p_win.winfo_rootx() + (p_win.winfo_width() - self.winfo_reqwidth()) // 2
        py = p_win.winfo_rooty() + (p_win.winfo_height() - self.winfo_reqheight()) // 2
        self.geometry(f"+{max(20, px)}+{max(20, py)}")
        self.deiconify()
        self.focus_set()

    def _on_confirm(self):
        self.closed_by_x = False
        self.result = True
        self.destroy()

    def _on_cancel(self):
        self.closed_by_x = False
        self.result = False
        self.destroy()

    def _on_close_x(self):
        self.closed_by_x = True
        self.result = False
        self.destroy()

    @classmethod
    def show_info(cls, parent: tk.Misc, title: str, message: str, wraplength: int = 460):
        dlg = cls(
            parent,
            title,
            message,
            kind="info",
            confirm_text="OK",
            confirm_variant="primary",
            wraplength=wraplength,
        )
        parent.wait_window(dlg)

    @classmethod
    def show_success(cls, parent: tk.Misc, title: str, message: str):
        dlg = cls(
            parent, title, message, kind="success", confirm_text="OK", confirm_variant="success"
        )
        parent.wait_window(dlg)

    @classmethod
    def show_warning(cls, parent: tk.Misc, title: str, message: str):
        dlg = cls(
            parent, title, message, kind="warning", confirm_text="OK", confirm_variant="primary"
        )
        parent.wait_window(dlg)

    @classmethod
    def show_error(cls, parent: tk.Misc, title: str, message: str):
        dlg = cls(
            parent, title, message, kind="error", confirm_text="OK", confirm_variant="primary"
        )
        parent.wait_window(dlg)

    @classmethod
    def ask_yes_no(
        cls,
        parent: tk.Misc,
        title: str,
        message: str,
        confirm_text: str = "はい",
        cancel_text: str = "いいえ",
        variant: str = "primary",
    ) -> bool:
        dlg = cls(
            parent,
            title,
            message,
            kind="question",
            confirm_text=confirm_text,
            cancel_text=cancel_text,
            confirm_variant=variant,
        )
        parent.wait_window(dlg)
        return dlg.result

class MultiTextReplacerApp:
    BG_APP = "#f3f5f9"
    BG_CARD = "#ffffff"
    BG_SURFACE = "#f8fafc"
    BG_BADGE = "#eff6ff"
    BORDER_SOFT = "#e2e8f0"
    BORDER_INPUT = "#cbd5e1"
    DIVIDER_COLOR = "#cbd5e1"
    TEXT_MAIN = "#0f172a"
    TEXT_SUB = "#64748b"
    ACCENT_BLUE = "#2563eb"
    ACCENT_GREEN = "#059669"

    ENCODING_OPTIONS = ["自動判別", "UTF-8", "UTF-8 (BOM付)", "Shift_JIS (CP932)", "EUC-JP"]
    NEWLINE_OPTIONS = ["変更しない", "CRLF (Windows)", "LF (Unix/Mac)", "CR (旧Mac)"]
    ZERO_ROW_OPTIONS = ["未変更として残す", "一覧から除外する"]
    STORAGE_FORMAT_OPTIONS = ["DB（.db / SQLite）", "JSON（.json）"]
    WEB_FILTER_PRESETS = [
        "*.html;*.htm;*.css;*.js;*.ts;*.json",
        "*.html;*.htm;*.css;*.js",
        "*.html;*.php;*.css;*.js",
        "*.json;*.xml;*.svg;*.txt",
        "*.txt;*.csv;*.md",
        "*.*",
    ]
    EXCLUDE_PRESETS = [
        "node_modules;.git;.svn;dist;build",
        "node_modules;.git",
        ".git;.svn",
        "",
    ]

    DEFAULT_WINDOW_GEOMETRY = "1020x760+156+156"
    DEFAULT_WINDOW_ZOOMED = "1"
    DEFAULT_RIGHT_PANED_SASH = "276"
    DEFAULT_TEXT_PANED_RATIO = 0.5
    DEFAULT_AUTO_SIZER = "0"
    DEFAULT_AUTO_SAVE_TEXTS = "0"
    DEFAULT_AUTO_SAVE_LAYOUT = "0"
    DEFAULT_SUB_ENABLED = "1"
    DEFAULT_PRESERVE_DATES = "0"
    DEFAULT_PRESERVE_MTIME = "0"
    DEFAULT_PRESERVE_CTIME = "0"
    DEFAULT_PRESERVE_ATIME = "0"
    DEFAULT_PREVIEW_BEFORE_REPLACE = "1"
    DEFAULT_CONFIRM_SEARCH = "1"
    DEFAULT_CONFIRM_REPLACE = "1"
    DEFAULT_SYNC_TEXT_SCROLL = "1"
    DEFAULT_ZERO_ROW_MODE = "未変更として残す"
    DEFAULT_HISTORY_LIMIT = "15"
    DEFAULT_BACKUP_ENABLED = "1"
    DEFAULT_BACKUP_MAX_GENS = "10"
    DEFAULT_BEGINNER_MODE = "1"
    DEFAULT_DEMO_COMPLETED_ONCE = "0"
    DEFAULT_SYNTAX_ENABLED = "0"
    DEFAULT_SYNTAX_LANG = "HTML"
    DEFAULT_SYNTAX_EXT_PATH = ""
    DEFAULT_SPECIAL_GLYPH_ENABLED = "1"
    DEFAULT_ENTITY_CONVERT_ENABLED = "0"
    DEFAULT_EDITOR_FONT_SIZE = 10
    DEFAULT_REGEX_ENABLED = "0"
    DEFAULT_REGEX_MODE = REGEX_MODE_BOTH
    DEFAULT_REGEX_MULTILINE = "1"
    DEFAULT_REGEX_DOTALL = "0"
    DEFAULT_REGEX_IGNORECASE = "0"
    DEFAULT_STORAGE_FORMAT = "db"
    DEFAULT_CUSTOM_STORAGE_PATH = ""
    DEFAULT_FILTER = "*.html;*.htm;*.css;*.js;*.ts;*.json"
    DEFAULT_EXCLUDE = "node_modules;.git;.svn;dist;build"
    DEFAULT_ENCODING = "自動判別"
    DEFAULT_NEWLINE = "変更しない"
    DEFAULT_COL_WIDTH_CHECK = 52

    ALL_COLUMNS = [
        ("status", "状態", 76, "center"),
        ("filename", "ファイル名", 210, "w"),
        ("path", "パス", 430, "w"),
        ("count", "個数", 74, "e"),
        ("encoding", "文字コード", 112, "center"),
        ("newline", "改行コード", 88, "center"),
    ]
    DEFAULT_VISIBLE_COLS = ["status", "filename", "path", "count"]

    def _has_active_editor_work(self) -> bool:
        try:
            before_val = self.before_text.get("1.0", "end-1c")
            after_val = self.after_text.get("1.0", "end-1c")
        except tk.TclError:
            before_val = ""
            after_val = ""
        return bool(
            before_val.strip()
            or after_val.strip()
            or self.dir_var.get().strip()
        )

    def _prompt_startup_demo(self):
        if not self._is_ui_alive() or self.is_running:
            return
        if not self.is_first_run or self.demo_completed_once:
            return

        editing_note = (
            "\n※ 現在テキスト編集中・入力中の内容がある場合、レクチャーモードを\n"
            "   開始すると作業中の入力内容は上書き・消去されます。\n"
            if self._has_active_editor_work()
            else "\n※ レクチャーモードを開始すると、画面上の入力欄や条件は\n"
            "   サンプル内容に上書きされます（作業中の入力内容は消去されます）。\n"
        )

        wants_demo = ModernDialog.ask_yes_no(
            self.root,
            "レクチャーモードのご案内",
            "このアプリの基本操作や使い方を案内するレクチャーモードです。\n"
            "安全な練習用フォルダを使って、検索・一括置換・バックアップ復元などの\n"
            "主要な流れを順番に体験できます。レクチャーモードを開始しますか？\n"
            f"{editing_note}\n"
            "※「ヘルプ」＞「レクチャーモード」から\n"
            " いつでも再実行できます。",
            confirm_text="開始する",
            cancel_text="今はしない",
            variant="primary",
        )
        if wants_demo:
            self.start_interactive_demo(skip_editing_confirm=True)
        else:
            self.demo_completed_once = True
            self._set_setting("demo_completed_once", "1")
            self._save_all_ui_state_now()

    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("MultiTextReplacer - 複数行テキスト一括置換")
        self.root.geometry(self.DEFAULT_WINDOW_GEOMETRY)
        self.root.minsize(860, 640)
        self.root.configure(bg=self.BG_APP)

        apply_titlebar_color(self.root, self.BG_CARD)

        self.app_base_dir = resolve_app_base_dir()
        self._apply_app_icon()

        self.uses_user_settings_dir = is_restricted_write_location(self.app_base_dir)
        self.default_settings_dir = (
            get_user_settings_dir()
            if self.uses_user_settings_dir
            else os.path.normpath(os.path.join(self.app_base_dir, _DEFAULT_SETTING_DIRNAME))
        )
        self.storage_locator_path = os.path.normpath(
            os.path.join(get_user_settings_dir(), _LOCATOR_FILENAME)
        )

        self.storage_consent_granted = False
        self.is_first_run = False
        self._json_store_corrupted = False
        self.storage_format = self.DEFAULT_STORAGE_FORMAT
        self.custom_storage_path = self.DEFAULT_CUSTOM_STORAGE_PATH
        self.storage_path = self._default_file_for_format(self.storage_format)
        self._mem_settings: dict[str, str] = {}
        self._mem_history: dict[str, list[tuple[str, float]]] = {}
        self._mem_presets: dict[str, dict] = {}

        self._is_loading_ui = True
        self._text_save_after_id: str | None = None
        self._layout_save_after_id: str | None = None
        self._highlight_after_ids: dict[str, str] = {}
        self._last_editable_widget: tk.Misc | None = None
        self._is_syncing_scroll = False
        self._last_tree_width: int | None = None
        self._dnd_wndprocs: list = []

        self.stop_event = threading.Event()
        self.is_running = False
        self.item_data: dict[str, dict] = {}
        self.last_anchor_item: str | None = None

        self.is_loading_anim = False
        self.anim_phase = 0.0
        self.anim_after_id: str | None = None

        self.col_dividers: list[tk.Frame] = []
        self._help_badges: list[tk.Canvas] = []

        self.exec_option_enabled = False
        self.exec_program_path = ""
        self.exec_extra_args = ""
        self.backup_enabled = self.DEFAULT_BACKUP_ENABLED == "1"
        self.backup_dir_path = ""
        self.backup_max_gens = int(self.DEFAULT_BACKUP_MAX_GENS)
        self.beginner_mode = self.DEFAULT_BEGINNER_MODE == "1"
        self.demo_completed_once = self.DEFAULT_DEMO_COMPLETED_ONCE == "1"
        self._demo_temp_dir: str | None = None
        self._demo_backup_dir: str | None = None
        self._demo_created_backup_dirs: list[str] = []
        self._demo_prev_backup_dir: str | None = None
        self._demo_prev_backup_enabled: bool | None = None
        self.syntax_highlight_enabled = False
        self.syntax_language = self.DEFAULT_SYNTAX_LANG
        self.syntax_ext_file_path = self.DEFAULT_SYNTAX_EXT_PATH
        self.active_syntax_specs: dict[str, dict] = copy.deepcopy(CUSTOM_SYNTAX_SPECS)
        self.special_glyph_enabled = True
        self.entity_convert_enabled = False
        self.editor_font_size = self.DEFAULT_EDITOR_FONT_SIZE
        self.regex_enabled = self.DEFAULT_REGEX_ENABLED == "1"
        self.regex_mode = self.DEFAULT_REGEX_MODE
        self.regex_multiline = self.DEFAULT_REGEX_MULTILINE == "1"
        self.regex_dotall = self.DEFAULT_REGEX_DOTALL == "1"
        self.regex_ignorecase = self.DEFAULT_REGEX_IGNORECASE == "1"
        self.preview_before_replace = True
        self.confirm_search = True
        self.confirm_replace = True
        self.sync_text_scroll = True
        self.zero_row_mode = self.DEFAULT_ZERO_ROW_MODE
        self.history_limit = int(self.DEFAULT_HISTORY_LIMIT)

        self.auto_sizer_var = tk.BooleanVar(value=False)
        self.auto_save_texts_var = tk.BooleanVar(value=False)
        self.auto_save_layout_var = tk.BooleanVar(value=False)
        self.preserve_dates_var = tk.BooleanVar(value=False)
        self.preserve_mtime_var = tk.BooleanVar(value=False)
        self.preserve_ctime_var = tk.BooleanVar(value=False)
        self.preserve_atime_var = tk.BooleanVar(value=False)
        self.visible_columns: list[str] = list(self.DEFAULT_VISIBLE_COLS)
        self.saved_col_widths: dict[str, int] = {}

        self._init_storage_with_consent()
        self._load_settings()

        self._setup_styles()
        self._create_checkbox_images()
        self._build_menubar()
        self._build_ui()
        self._apply_visible_columns()
        self._restore_ui_state()
        self._bind_shortcuts_and_context_menus()
        self._enable_drag_and_drop()
        self._load_history_to_combos()
        self._refresh_undo_redo_buttons()
        self._apply_text_decorations_all()
        self._refresh_beginner_badges()

        self._is_loading_ui = False
        self._apply_app_icon()
        self._safe_ui_after(200, self._apply_app_icon)
        self.root.protocol("WM_DELETE_WINDOW", self.on_exit)
        self.root.bind(
            "<FocusIn>",
            lambda _e: self._safe_ui_after(0, self._apply_app_icon),
            add="+",
        )
        if self.is_first_run and not self.demo_completed_once:
            self._safe_ui_after(650, self._prompt_startup_demo)

    def _get_regex_mode_summary(self) -> str:
        if not self.regex_enabled:
            return "正規表現: オフ"
        mode_key = regex_mode_to_key(self.regex_mode)
        m_lbl = (
            "検索のみ" if mode_key == REGEX_MODE_SEARCH_ONLY
            else "置換後のみ" if mode_key == REGEX_MODE_REPLACE_ONLY
            else "両方"
        )
        flags = []
        if self.regex_multiline:
            flags.append("MULTILINE")
        if self.regex_dotall:
            flags.append("DOTALL")
        if self.regex_ignorecase:
            flags.append("IGNORECASE")
        f_txt = f" [{', '.join(flags)}]" if flags else ""
        return f"正規表現: オン（{m_lbl}{f_txt}）"

    def _prepare_search_matcher(self, search_str: str) -> tuple[re.Pattern | None, str | None]:
        mode_key = regex_mode_to_key(self.regex_mode)
        use_search_regex = bool(
            self.regex_enabled and mode_key in (REGEX_MODE_SEARCH_ONLY, REGEX_MODE_BOTH)
        )
        if not use_search_regex:
            return None, None
        norm_search = search_str.replace("\r\n", "\n").replace("\r", "\n")
        return compile_search_regex(
            norm_search,
            multiline=self.regex_multiline,
            dotall=self.regex_dotall,
            ignorecase=self.regex_ignorecase,
        )

    def _is_ui_alive(self) -> bool:
        try:
            return bool(self.root and self.root.winfo_exists())
        except tk.TclError:
            return False

    def _safe_ui_after(self, delay_ms: int, callback, *args):
        if not self._is_ui_alive():
            return None
        try:
            return self.root.after(delay_ms, callback, *args)
        except tk.TclError:
            return None

    def _sanitize_storage_path(self, path_str: str) -> str:
        cleaned = (path_str or "").strip()
        if not cleaned:
            return ""
        if is_temp_path(cleaned):
            return ""
        return os.path.normpath(cleaned)

    def _resolve_app_icon_path(self) -> str | None:
        script_dir = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
        candidates = [
            os.path.join(self.app_base_dir, "app.ico"),
            os.path.join(script_dir, "app.ico"),
            os.path.join(getattr(sys, "_MEIPASS", script_dir), "app.ico"),
        ]
        seen: set[str] = set()
        for path in candidates:
            norm = os.path.normpath(path)
            key = os.path.normcase(norm)
            if key in seen:
                continue
            seen.add(key)
            if os.path.isfile(norm):
                return norm
        return None

    def _apply_app_icon(self):
        if not self._is_ui_alive():
            return
        icon_path = self._resolve_app_icon_path()
        if not icon_path:
            return
        try:
            self.root.iconbitmap(default=icon_path)
        except tk.TclError:
            try:
                self.root.iconbitmap(icon_path)
            except tk.TclError:
                pass

    def _default_file_for_format(self, fmt: str, folder: str | None = None) -> str:
        target_folder = os.path.normpath(folder or self.default_settings_dir)
        fmt_norm = self._normalize_storage_format(fmt)
        ext = "json" if fmt_norm == "json" else "db"
        return os.path.normpath(os.path.join(target_folder, f"{_CONFIG_BASENAME}.{ext}"))

    @staticmethod
    def _normalize_storage_format(fmt: str | None) -> str:
        val = (fmt or "").strip().lower()
        if "json" in val:
            return "json"
        return "db"

    def _storage_label_for_format(self, fmt: str | None) -> str:
        return "JSON（.json）" if self._normalize_storage_format(fmt) == "json" else "DB（.db / SQLite）"

    def _get_active_storage_format(self) -> str:
        return self._normalize_storage_format(self.storage_format)

    def _resolve_storage_file_path(self, fmt: str, custom_path: str) -> str:
        fmt_clean = self._normalize_storage_format(fmt)
        raw = self._sanitize_storage_path(custom_path)
        if not raw:
            return self._default_file_for_format(fmt_clean, self.default_settings_dir)

        if not os.path.isabs(raw):
            base_for_rel = (
                get_user_settings_dir() if self.uses_user_settings_dir else self.app_base_dir
            )
            norm = os.path.normpath(os.path.join(base_for_rel, raw))
        else:
            norm = os.path.normpath(raw)

        if is_temp_path(norm):
            return self._default_file_for_format(fmt_clean, self.default_settings_dir)

        if os.path.isdir(norm) or custom_path.strip().endswith(("/", "\\")):
            ext = "json" if fmt_clean == "json" else "db"
            return os.path.normpath(os.path.join(norm, f"{_CONFIG_BASENAME}.{ext}"))

        root_no_ext, ext_cur = os.path.splitext(norm)
        desired_ext = ".json" if fmt_clean == "json" else ".db"
        if ext_cur.lower() in (".db", ".json"):
            return os.path.normpath(root_no_ext + desired_ext)
        return os.path.normpath(norm + desired_ext)

    def _read_storage_locator(self) -> tuple[str | None, str | None, str]:
        candidate_locators = [
            self.storage_locator_path,
            os.path.normpath(os.path.join(self.default_settings_dir, _LOCATOR_FILENAME)),
        ]
        for loc_path in dict.fromkeys(candidate_locators):
            if not os.path.isfile(loc_path):
                continue
            try:
                with sqlite3.connect(loc_path) as conn:
                    rows = dict(conn.execute("SELECT key, value FROM locator").fetchall())
                fmt_raw = rows.get("storage_format")
                cpath = self._sanitize_storage_path(rows.get("custom_storage_path", ""))
                spath_raw = self._sanitize_storage_path(rows.get("storage_path", ""))
                if fmt_raw:
                    fmt_clean = self._normalize_storage_format(fmt_raw)
                    resolved = self._resolve_storage_file_path(fmt_clean, cpath or spath_raw)
                    if os.path.isfile(resolved) and not is_temp_path(resolved):
                        return fmt_clean, resolved, cpath
                    if spath_raw and os.path.isfile(spath_raw) and not is_temp_path(spath_raw):
                        return fmt_clean, os.path.normpath(spath_raw), cpath
            except sqlite3.Error:
                continue
        return None, None, ""

    def _write_storage_locator(self):
        if not self.storage_consent_granted:
            return
        if is_temp_path(self.storage_locator_path) or is_temp_path(self.storage_path):
            return
        try:
            parent = os.path.dirname(self.storage_locator_path)
            if parent:
                os.makedirs(parent, exist_ok=True)
            with sqlite3.connect(self.storage_locator_path) as conn:
                conn.execute(
                    "CREATE TABLE IF NOT EXISTS locator (key TEXT PRIMARY KEY, value TEXT NOT NULL)"
                )
                conn.executemany(
                    "INSERT OR REPLACE INTO locator (key, value) VALUES (?, ?)",
                    [
                        ("storage_format", self.storage_format),
                        ("storage_path", self.storage_path),
                        ("custom_storage_path", self.custom_storage_path),
                    ],
                )
                conn.commit()
        except (OSError, sqlite3.Error):
            pass

    def _collect_existing_storage_candidates(self) -> list[dict]:
        """プログラム直下・ユーザー領域に存在する設定ファイル候補を収集する"""
        prog_dir = os.path.normpath(os.path.join(self.app_base_dir, _DEFAULT_SETTING_DIRNAME))
        user_dir = os.path.normpath(get_user_settings_dir())

        scope_dirs: list[tuple[str, str]] = []
        if os.path.normcase(prog_dir) != os.path.normcase(user_dir):
            scope_dirs.append(("プログラム直下", prog_dir))
            scope_dirs.append(("ユーザーフォルダ", user_dir))
        else:
            scope_dirs.append(("設定フォルダ", user_dir))

        candidates: list[dict] = []
        seen_paths: set[str] = set()

        for scope_label, s_dir in scope_dirs:
            for fmt in ("json", "db"):
                fpath = self._default_file_for_format(fmt, s_dir)
                if not os.path.isfile(fpath) or is_temp_path(fpath):
                    continue
                norm_p = os.path.normcase(os.path.abspath(fpath))
                if norm_p in seen_paths:
                    continue
                seen_paths.add(norm_p)
                try:
                    mtime_str = datetime.datetime.fromtimestamp(
                        os.path.getmtime(fpath)
                    ).strftime("%Y-%m-%d %H:%M:%S")
                except OSError:
                    mtime_str = "不明"
                candidates.append(
                    {
                        "scope": scope_label,
                        "dir": s_dir,
                        "fmt": fmt,
                        "path": os.path.normpath(fpath),
                        "mtime": mtime_str,
                    }
                )
        return candidates

    def _remove_sysmenu_style(self, win: tk.Toplevel):
        """Windows で WS_SYSMENU を外して右上の × ボタンを非表示にし、Alt+F4 も抑止する"""
        win.protocol("WM_DELETE_WINDOW", lambda: None)
        win.bind("<Alt-F4>", lambda _e: "break")
        if sys.platform != "win32":
            return

        def _apply_style():
            try:
                if not win.winfo_exists():
                    return
                win.update_idletasks()
                user32 = ctypes.windll.user32
                raw_id = win.winfo_id()
                parent_hwnd = user32.GetParent(raw_id)
                hwnd = wintypes.HWND(parent_hwnd if parent_hwnd else raw_id)

                gwl_style = -16
                ws_sysmenu = 0x00080000
                swp_nosize = 0x0001
                swp_nomove = 0x0002
                swp_nozorder = 0x0004
                swp_framechanged = 0x0020

                is_64bit = ctypes.sizeof(ctypes.c_void_p) == 8
                long_ptr_type = ctypes.c_size_t if is_64bit else ctypes.c_ulong

                get_style = user32.GetWindowLongPtrW if is_64bit else user32.GetWindowLongW
                set_style = user32.SetWindowLongPtrW if is_64bit else user32.SetWindowLongW
                get_style.argtypes = [wintypes.HWND, ctypes.c_int]
                get_style.restype = long_ptr_type
                set_style.argtypes = [wintypes.HWND, ctypes.c_int, long_ptr_type]
                set_style.restype = long_ptr_type

                user32.SetWindowPos.argtypes = [
                    wintypes.HWND,
                    wintypes.HWND,
                    ctypes.c_int,
                    ctypes.c_int,
                    ctypes.c_int,
                    ctypes.c_int,
                    ctypes.c_uint,
                ]
                user32.SetWindowPos.restype = wintypes.BOOL

                cur_style = int(get_style(hwnd, gwl_style))
                if cur_style & ws_sysmenu:
                    new_style = cur_style & ~ws_sysmenu
                    set_style(hwnd, gwl_style, new_style)
                    user32.SetWindowPos(
                        hwnd,
                        None,
                        0,
                        0,
                        0,
                        0,
                        swp_nosize | swp_nomove | swp_nozorder | swp_framechanged,
                    )
            except Exception:
                pass

        _apply_style()
        win.after(10, _apply_style)

    def _prompt_choose_storage_candidate(self, candidates: list[dict]) -> dict:
        """複数箇所に設定ファイルがある場合に、読み込むファイルをユーザーに選ばせる"""
        dlg = tk.Toplevel(self.root)
        dlg.title("設定ファイルの読み込み元を選択")
        dlg.geometry("700x340")
        dlg.minsize(540, 260)
        dlg.resizable(True, True)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=14)
        frame.pack(fill=tk.BOTH, expand=True)

        tk.Label(
            frame,
            text="ユーザーフォルダとプログラム直下の両方に設定ファイルが見つかりました。\n"
            "どちらを読み込みますか？（いずれかを選択して確定してください）",
            justify=tk.LEFT,
            anchor="w",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(fill=tk.X, pady=(0, 8))

        list_wrap = tk.Frame(frame, bg=self.BG_SURFACE, relief=tk.SOLID, bd=1)
        list_wrap.pack(fill=tk.BOTH, expand=True, pady=(0, 12))

        lb = tk.Listbox(
            list_wrap,
            font=("Meiryo UI", 9),
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            selectbackground="#eff6ff",
            selectforeground=self.ACCENT_BLUE,
            exportselection=False,
            bd=0,
            highlightthickness=0,
            height=6,
        )
        vsb = ModernScrollbar(
            list_wrap,
            orient=tk.VERTICAL,
            command=lb.yview,
            bg_track=self.BG_SURFACE,
            thickness=10,
            always_show=False,
        )
        hsb = ModernScrollbar(
            list_wrap,
            orient=tk.HORIZONTAL,
            command=lb.xview,
            bg_track=self.BG_SURFACE,
            thickness=10,
            always_show=False,
        )
        lb.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)

        lb.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")
        hsb.grid(row=1, column=0, sticky="ew")
        list_wrap.grid_rowconfigure(0, weight=1)
        list_wrap.grid_columnconfigure(0, weight=1)

        for cand in candidates:
            lb.insert(
                tk.END,
                f"[{cand['scope']}]  {cand['path']}   (更新: {cand['mtime']})",
            )
        lb.selection_set(0)
        lb.activate(0)

        def _sync_list_scrollbars(_e=None):
            try:
                lb.update_idletasks()
                yf, yl = lb.yview()
                xf, xl = lb.xview()
                vsb.set(yf, yl)
                hsb.set(xf, xl)
            except tk.TclError:
                pass

        list_wrap.bind("<Configure>", _sync_list_scrollbars)
        dlg.after(30, _sync_list_scrollbars)

        chosen_idx = {"idx": 0}

        def confirm_choice():
            sel = lb.curselection()
            chosen_idx["idx"] = int(sel[0]) if sel else 0
            dlg.destroy()

        btn_row = tk.Frame(frame, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X)

        RoundedButton(
            btn_row,
            text="この設定を読み込む",
            command=confirm_choice,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=156,
            height=30,
            radius=8,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT)

        dlg.bind("<Return>", lambda _e: confirm_choice())
        lb.bind("<Double-Button-1>", lambda _e: confirm_choice())

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        self._remove_sysmenu_style(dlg)
        dlg.lift()
        dlg.focus_set()
        self.root.wait_window(dlg)
        return candidates[chosen_idx["idx"]]

    def _prompt_delete_stale_db_when_json_exists(self, json_path: str):
        """同一フォルダに .json 設定ファイルがある場合に、対応する .db を削除するかユーザーに尋ねる"""
        if not json_path or is_temp_path(json_path):
            return
        parent_dir = os.path.dirname(os.path.abspath(json_path))
        db_path = os.path.normpath(os.path.join(parent_dir, f"{_CONFIG_BASENAME}.db"))
        if not os.path.isfile(db_path):
            return

        should_delete = ModernDialog.ask_yes_no(
            self.root,
            "旧DBファイルの削除確認",
            f"JSON設定ファイルが見つかりました:\n{json_path}\n\n"
            f"同じ場所に古いDBファイルが存在します:\n{db_path}\n\n"
            "この .db ファイルを削除しますか？",
            confirm_text="削除する",
            cancel_text="残す",
            variant="primary",
        )
        if not should_delete:
            return

        failed_msgs: list[str] = []
        for target_p in (db_path, f"{db_path}-wal", f"{db_path}-shm"):
            if os.path.isfile(target_p):
                try:
                    os.remove(target_p)
                except OSError as exc:
                    failed_msgs.append(f"{target_p}: {exc}")

        if failed_msgs:
            ModernDialog.show_warning(
                self.root,
                "DB削除エラー",
                "一部のファイルを削除できませんでした。\n\n" + "\n".join(failed_msgs),
            )
        elif hasattr(self, "status_msg_var"):
            self.status_msg_var.set(f"旧DBファイルを削除しました: {db_path}")

    def _detect_existing_storage(self):
        candidates = self._collect_existing_storage_candidates()
        scopes_found = {c["scope"] for c in candidates}

        if len(scopes_found) >= 2:
            picked = self._prompt_choose_storage_candidate(candidates)
            self.default_settings_dir = picked["dir"]
            if picked["fmt"] == "json":
                self._prompt_delete_stale_db_when_json_exists(picked["path"])
            return picked["fmt"], picked["path"], ""

        loc_fmt, loc_path, loc_custom = self._read_storage_locator()
        if loc_fmt and loc_path:
            if loc_fmt == "json" and os.path.isfile(loc_path):
                self._prompt_delete_stale_db_when_json_exists(loc_path)
                return "json", loc_path, loc_custom
            default_json = self._default_file_for_format("json", self.default_settings_dir)
            if os.path.isfile(default_json):
                self._prompt_delete_stale_db_when_json_exists(default_json)
                return "json", default_json, loc_custom
            return loc_fmt, loc_path, loc_custom

        search_dirs = list(
            dict.fromkeys([self.default_settings_dir, get_user_settings_dir()])
        )
        for s_dir in search_dirs:
            default_json = self._default_file_for_format("json", s_dir)
            default_db = self._default_file_for_format("db", s_dir)
            if os.path.isfile(default_json):
                self._prompt_delete_stale_db_when_json_exists(default_json)
                return "json", default_json, ""
            if os.path.isfile(default_db):
                return "db", default_db, ""
        return None, None, ""

    def _fallback_storage_to_user_or_memory(
        self, failed_path: str, reason: str, snapshot: dict | None = None
    ) -> bool:
        user_dir = get_user_settings_dir()
        user_file = self._default_file_for_format(self.storage_format, user_dir)
        same_as_user = os.path.normcase(os.path.abspath(failed_path)) == os.path.normcase(
            os.path.abspath(user_file)
        )

        if not same_as_user:
            use_user = ModernDialog.ask_yes_no(
                self.root,
                "保存先の切り替え確認",
                f"設定ファイルを保存できませんでした（{reason}）。\n"
                f"対象パス:\n{failed_path}\n\n"
                f"ユーザー領域に保存先を切り替えますか？\n"
                f"切替先:\n{user_file}",
                confirm_text="ユーザー領域に保存",
                cancel_text="メモリのみで続行",
            )
            if use_user:
                self.default_settings_dir = user_dir
                self.uses_user_settings_dir = True
                self.custom_storage_path = ""
                self.storage_path = user_file
                try:
                    self._ensure_storage_initialized(allow_fallback=False)
                    if snapshot:
                        self._import_store_snapshot(snapshot)
                    self._write_storage_locator()
                    return True
                except OSError as exc2:
                    ModernDialog.show_warning(
                        self.root,
                        "保存先切替エラー",
                        f"ユーザー領域への保存にも失敗しました。\nメモリ上のみで動作を継続します。\n\n{exc2}",
                    )

        self.storage_consent_granted = False
        if snapshot:
            self._mem_settings = dict(snapshot.get("settings", {}))
        return False

    def _init_storage_with_consent(self):
        found_fmt, found_path, found_custom = self._detect_existing_storage()
        if found_fmt and found_path:
            self.storage_format = found_fmt
            self.storage_path = found_path
            self.custom_storage_path = found_custom
            self.storage_consent_granted = True
            self.is_first_run = False
            if self._ensure_storage_initialized():
                self._write_storage_locator()
            return

        self.is_first_run = True
        self.storage_format = self.DEFAULT_STORAGE_FORMAT
        self.custom_storage_path = self.DEFAULT_CUSTOM_STORAGE_PATH
        self.storage_path = self._default_file_for_format(
            self.storage_format, self.default_settings_dir
        )

        location_note = (
            "※ 設置先フォルダは書き込みが制限される領域のため、既定でユーザー領域を使用します。\n"
            if self.uses_user_settings_dir
            else ""
        )
        agreed = ModernDialog.ask_yes_no(
            self.root,
            "設定ファイルの作成確認",
            "初回起動のため、設定やプリセットを保存するファイルを作成しますか？\n\n"
            f"・既定の保存先: {self.default_settings_dir}\n"
            "・保存形式: .db（設定画面から任意パス・.json へ変更可能）\n"
            f"{location_note}"
            "※「作成しない」を選んでもアプリは利用できます（設定は終了時に破棄されます）。",
            confirm_text="作成する",
            cancel_text="作成しない",
        )
        self.storage_consent_granted = bool(agreed)
        if self.storage_consent_granted:
            if self._ensure_storage_initialized():
                self._set_settings_bulk(
                    {
                        "auto_save_texts": "1",
                        "auto_save_layout": "1",
                    }
                )
                self._write_storage_locator()

    def _ensure_storage_initialized(self, allow_fallback: bool = True) -> bool:
        if not self.storage_consent_granted:
            return False
        self.storage_format = self._normalize_storage_format(self.storage_format)
        if is_temp_path(self.storage_path):
            self.storage_path = self._default_file_for_format(
                self.storage_format, self.default_settings_dir
            )
        parent = os.path.dirname(self.storage_path)
        try:
            if parent:
                os.makedirs(parent, exist_ok=True)
            if self.storage_format == "json":
                if not os.path.isfile(self.storage_path):
                    self._write_json_store(
                        {"settings": {}, "history": {}, "presets": {}},
                        allow_fallback=False,
                    )
            else:
                with sqlite3.connect(self.storage_path) as conn:
                    conn.execute("PRAGMA journal_mode=WAL")
                    conn.execute(
                        "CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT NOT NULL)"
                    )
                    conn.execute(
                        "CREATE TABLE IF NOT EXISTS history ("
                        "category TEXT NOT NULL, item TEXT NOT NULL, updated_at REAL NOT NULL, "
                        "PRIMARY KEY (category, item))"
                    )
                    conn.execute(
                        "CREATE TABLE IF NOT EXISTS presets ("
                        "name TEXT PRIMARY KEY, before_text TEXT NOT NULL, after_text TEXT NOT NULL, "
                        "preserve_dates TEXT NOT NULL DEFAULT '0', "
                        "preserve_mtime TEXT NOT NULL DEFAULT '0', "
                        "preserve_ctime TEXT NOT NULL DEFAULT '0', "
                        "preserve_atime TEXT NOT NULL DEFAULT '0', "
                        "updated_at REAL NOT NULL)"
                    )
                    existing_cols = {
                        row[1] for row in conn.execute("PRAGMA table_info(presets)").fetchall()
                    }
                    if "preserve_dates" not in existing_cols:
                        conn.execute(
                            "ALTER TABLE presets ADD COLUMN preserve_dates TEXT NOT NULL DEFAULT '0'"
                        )
                    if "preserve_mtime" not in existing_cols:
                        conn.execute(
                            "ALTER TABLE presets ADD COLUMN preserve_mtime TEXT NOT NULL DEFAULT '0'"
                        )
                    if "preserve_ctime" not in existing_cols:
                        conn.execute(
                            "ALTER TABLE presets ADD COLUMN preserve_ctime TEXT NOT NULL DEFAULT '0'"
                        )
                    if "preserve_atime" not in existing_cols:
                        conn.execute(
                            "ALTER TABLE presets ADD COLUMN preserve_atime TEXT NOT NULL DEFAULT '0'"
                        )
                    conn.commit()
            return True
        except (OSError, sqlite3.Error) as exc:
            if not allow_fallback:
                raise
            return self._fallback_storage_to_user_or_memory(self.storage_path, str(exc))

    def _quarantine_corrupt_json_file(self, filepath: str) -> str | None:
        if not os.path.isfile(filepath):
            return None
        stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
        quarantine_path = f"{filepath}.corrupt_{stamp}"
        try:
            shutil.copy2(filepath, quarantine_path)
            return quarantine_path
        except OSError:
            return None

    def _read_json_store(self) -> dict:
        if not os.path.isfile(self.storage_path):
            return {"settings": {}, "history": {}, "presets": {}}
        try:
            with open(self.storage_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                self._json_store_corrupted = False
                return {
                    "settings": data.get("settings", {}) if isinstance(data.get("settings"), dict) else {},
                    "history": data.get("history", {}) if isinstance(data.get("history"), dict) else {},
                    "presets": data.get("presets", {}) if isinstance(data.get("presets"), dict) else {},
                }
        except Exception:
            pass

        if not self._json_store_corrupted:
            self._json_store_corrupted = True
            q_path = self._quarantine_corrupt_json_file(self.storage_path)
            q_note = f"\n破損ファイルの退避先:\n{q_path}" if q_path else ""
            if self._is_ui_alive():
                ModernDialog.show_warning(
                    self.root,
                    "JSON設定ファイル破損の警告",
                    f"JSON設定ファイルの読み込みに失敗しました。\n"
                    f"既存データの消失を防ぐため、破損ファイルへの自動上書きを停止しました。\n"
                    f"対象:\n{self.storage_path}{q_note}",
                )
        return {"settings": {}, "history": {}, "presets": {}}

    def _write_json_store(self, payload: dict, allow_fallback: bool = True) -> bool:
        if not self.storage_consent_granted:
            return False
        if is_temp_path(self.storage_path):
            return False
        if self._json_store_corrupted:
            return False
        parent = os.path.dirname(self.storage_path)
        try:
            if parent:
                os.makedirs(parent, exist_ok=True)
            with open(self.storage_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False, indent=2)
            return True
        except OSError as exc:
            if not allow_fallback:
                raise
            return self._fallback_storage_to_user_or_memory(
                self.storage_path, str(exc), snapshot=payload
            )

    def _export_current_store_snapshot(self) -> dict:
        settings_out: dict[str, str] = {}
        history_out: dict[str, list[dict]] = {}
        presets_out: dict[str, dict] = {}

        if not self.storage_consent_granted:
            settings_out = dict(self._mem_settings)
            for cat, rows in self._mem_history.items():
                history_out[cat] = [{"item": it, "updated_at": ts} for it, ts in rows]
            for name, p_d in self._mem_presets.items():
                presets_out[name] = dict(p_d)
            return {"settings": settings_out, "history": history_out, "presets": presets_out}

        if self.storage_format == "json":
            return self._read_json_store()

        try:
            with sqlite3.connect(self.storage_path) as conn:
                for k, v in conn.execute("SELECT key, value FROM settings"):
                    settings_out[k] = v
                for cat, it, ts in conn.execute("SELECT category, item, updated_at FROM history"):
                    history_out.setdefault(cat, []).append({"item": it, "updated_at": ts})
                for name, b_t, a_t, pd, pm, pc, pa, ts in conn.execute(
                    "SELECT name, before_text, after_text, preserve_dates, preserve_mtime, preserve_ctime, preserve_atime, updated_at FROM presets"
                ):
                    presets_out[name] = {
                        "before_text": b_t,
                        "after_text": a_t,
                        "preserve_dates": pd,
                        "preserve_mtime": pm,
                        "preserve_ctime": pc,
                        "preserve_atime": pa,
                        "updated_at": ts,
                    }
        except sqlite3.Error:
            pass
        return {"settings": settings_out, "history": history_out, "presets": presets_out}

    def _verify_store_integrity(
        self, fmt: str, filepath: str, expected_snapshot: dict | None = None
    ) -> bool:
        if not os.path.isfile(filepath) or os.path.getsize(filepath) <= 0:
            return False
        if fmt == "json":
            try:
                with open(filepath, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                return isinstance(loaded, dict) and all(
                    k in loaded for k in ("settings", "history", "presets")
                )
            except Exception:
                return False
        try:
            with sqlite3.connect(filepath) as conn:
                chk = conn.execute("PRAGMA integrity_check").fetchone()
                if not chk or str(chk[0]).lower() != "ok":
                    return False
                tables = {
                    r[0]
                    for r in conn.execute(
                        "SELECT name FROM sqlite_master WHERE type='table'"
                    ).fetchall()
                }
                if not {"settings", "history", "presets"}.issubset(tables):
                    return False
                if expected_snapshot:
                    exp_s_cnt = len(expected_snapshot.get("settings", {}))
                    cur_s_cnt = conn.execute("SELECT COUNT(*) FROM settings").fetchone()[0]
                    if exp_s_cnt > 0 and cur_s_cnt == 0:
                        return False
            return True
        except sqlite3.Error:
            return False

    def _import_store_snapshot(self, snapshot: dict):
        if not self.storage_consent_granted:
            self._mem_settings = dict(snapshot.get("settings", {}))
            return

        if self.storage_format == "json":
            if self._json_store_corrupted:
                return
            self._write_json_store(snapshot)
            return

        if not self._ensure_storage_initialized():
            return
        try:
            with sqlite3.connect(self.storage_path) as conn:
                for k, v in snapshot.get("settings", {}).items():
                    conn.execute("INSERT OR REPLACE INTO settings (key, value) VALUES (?, ?)", (k, str(v)))
                for cat, entries in snapshot.get("history", {}).items():
                    for ent in entries:
                        conn.execute(
                            "INSERT OR REPLACE INTO history (category, item, updated_at) VALUES (?, ?, ?)",
                            (cat, str(ent.get("item", "")), float(ent.get("updated_at", 0.0))),
                        )
                for name, p_ent in snapshot.get("presets", {}).items():
                    conn.execute(
                        "INSERT OR REPLACE INTO presets "
                        "(name, before_text, after_text, preserve_dates, preserve_mtime, preserve_ctime, preserve_atime, updated_at) "
                        "VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                        (
                            name,
                            str(p_ent.get("before_text", "")),
                            str(p_ent.get("after_text", "")),
                            str(p_ent.get("preserve_dates", "0")),
                            str(p_ent.get("preserve_mtime", "0")),
                            str(p_ent.get("preserve_ctime", "0")),
                            str(p_ent.get("preserve_atime", "0")),
                            float(p_ent.get("updated_at", 0.0)),
                        ),
                    )
                conn.commit()
        except (OSError, sqlite3.Error) as exc:
            self._fallback_storage_to_user_or_memory(self.storage_path, str(exc), snapshot=snapshot)

    def _safe_remove_file_with_retry(self, target_path: str) -> tuple[bool, str | None]:
        """使用中ロックを想定し、GC後に数回リトライしてファイル削除を試みる"""
        if not os.path.isfile(target_path):
            return True, None
        gc.collect()
        last_exc: OSError | None = None
        for _ in range(3):
            try:
                os.remove(target_path)
                return True, None
            except OSError as exc:
                last_exc = exc
                time.sleep(0.05)
        return False, f"{target_path}: {last_exc}"

    def _remove_sidecar_files(self, base_file_path: str) -> list[str]:
        """対象DBパスに紐づく -wal / -shm ファイルを削除し、失敗したパス一覧を返す"""
        failed: list[str] = []
        for suffix in ("-wal", "-shm"):
            sidecar = f"{base_file_path}{suffix}"
            if os.path.isfile(sidecar):
                ok, err_msg = self._safe_remove_file_with_retry(sidecar)
                if not ok and err_msg:
                    failed.append(err_msg)
        return failed

    def _prompt_old_db_action_after_json_migration(self, old_db_path: str) -> str:
        """JSONへの移行完了後、旧 .db ファイルの扱い（削除／退避して削除／残す）をユーザーに選択させる"""
        dlg = tk.Toplevel(self.root)
        dlg.title("旧DBファイルの取り扱い選択")
        dlg.geometry("540x240")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        chosen_action = {"val": "keep"}

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=20, pady=16)
        frame.pack(fill=tk.BOTH, expand=True)

        tk.Label(
            frame,
            text="JSON設定ファイルへの移行が完了しました。\n"
            "移行元の旧DBファイル（および関連する -wal / -shm）をどのように扱いますか？",
            justify=tk.LEFT,
            anchor="w",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(fill=tk.X, pady=(0, 6))

        tk.Label(
            frame,
            text=f"対象パス:\n{old_db_path}",
            justify=tk.LEFT,
            anchor="w",
            wraplength=490,
            bg=self.BG_SURFACE,
            fg=self.TEXT_SUB,
            font=("Consolas", 8),
            padx=8,
            pady=6,
        ).pack(fill=tk.X, pady=(0, 14))

        def _select_and_close(action_key: str):
            chosen_action["val"] = action_key
            dlg.destroy()

        btn_row = tk.Frame(frame, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X, side=tk.BOTTOM)

        RoundedButton(
            btn_row,
            text="残す",
            command=lambda: _select_and_close("keep"),
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=84,
            height=30,
            radius=8,
        ).pack(side=tk.RIGHT)

        RoundedButton(
            btn_row,
            text="退避して削除",
            command=lambda: _select_and_close("backup"),
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=116,
            height=30,
            radius=8,
        ).pack(side=tk.RIGHT, padx=(0, 8))

        RoundedButton(
            btn_row,
            text="削除する",
            command=lambda: _select_and_close("delete"),
            bg_outer=self.BG_CARD,
            variant="primary",
            width=96,
            height=30,
            radius=8,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT, padx=(0, 8))

        dlg.bind("<Escape>", lambda _e: _select_and_close("keep"))
        dlg.protocol("WM_DELETE_WINDOW", lambda: _select_and_close("keep"))

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.focus_set()
        self.root.wait_window(dlg)
        return chosen_action["val"]

    def _dispose_migrated_old_storage(self, old_storage_path: str, old_fmt: str):
        """移行完了後に旧ストレージ（特に旧 .db）を削除または退避する"""
        if not old_storage_path or not os.path.isfile(old_storage_path):
            return
        if os.path.normcase(os.path.abspath(old_storage_path)) == os.path.normcase(
            os.path.abspath(self.storage_path)
        ):
            return

        if old_fmt == "db" and self.storage_format == "json":
            action = self._prompt_old_db_action_after_json_migration(old_storage_path)
            if action == "keep":
                if hasattr(self, "status_msg_var"):
                    self.status_msg_var.set(f"旧DBファイルを残しました: {old_storage_path}")
                return

            failed: list[str] = []
            if action == "backup":
                stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
                bak_old = f"{old_storage_path}.{stamp}.migrated_bak"
                try:
                    shutil.copy2(old_storage_path, bak_old)
                except OSError as exc:
                    ModernDialog.show_warning(
                        self.root,
                        "退避エラー",
                        f"旧DBファイルの退避に失敗したため、削除を中止しました。\n\n{exc}",
                    )
                    return

            ok_main, main_err = self._safe_remove_file_with_retry(old_storage_path)
            if not ok_main and main_err:
                failed.append(main_err)

            failed.extend(self._remove_sidecar_files(old_storage_path))

            if failed:
                ModernDialog.show_warning(
                    self.root,
                    "旧DB削除スキップ（使用中の可能性）",
                    "プログラムや他プロセスがファイルを参照中のため、一部の旧DBファイルを削除できませんでした。\n"
                    "JSONへの移行自体は完了しています。アプリ終了後に該当ファイルを確認・削除してください。\n\n"
                    + "\n".join(failed),
                )
                if hasattr(self, "status_msg_var"):
                    self.status_msg_var.set("旧DBファイルが使用中のため削除をスキップしました（JSON移行は完了）")
            elif hasattr(self, "status_msg_var"):
                verb = "退避して削除" if action == "backup" else "削除"
                self.status_msg_var.set(f"旧DBファイルを{verb}しました: {old_storage_path}")
            return

        try:
            bak_old = f"{old_storage_path}.migrated_bak"
            try:
                shutil.copy2(old_storage_path, bak_old)
            except OSError:
                pass
            self._safe_remove_file_with_retry(old_storage_path)
            self._remove_sidecar_files(old_storage_path)
        except OSError:
            pass

    def _apply_storage_change(self, new_fmt: str, new_custom_path: str) -> bool:
        fmt_clean = self._normalize_storage_format(new_fmt)
        raw_path = self._sanitize_storage_path(new_custom_path)
        target_path = self._resolve_storage_file_path(fmt_clean, raw_path)

        same_fmt = fmt_clean == self.storage_format
        same_path = os.path.normcase(os.path.abspath(target_path)) == os.path.normcase(
            os.path.abspath(self.storage_path)
        )

        if not self.storage_consent_granted:
            agreed = ModernDialog.ask_yes_no(
                self.root,
                "設定ファイルの作成確認",
                f"設定ファイルを以下の場所・形式で作成しますか？\n\n{target_path}",
                confirm_text="作成する",
                cancel_text="キャンセル",
            )
            if not agreed:
                return False
            snap = self._export_current_store_snapshot()
            self.storage_consent_granted = True
            self.storage_format = fmt_clean
            self.custom_storage_path = raw_path
            self.storage_path = target_path
            if not self._ensure_storage_initialized():
                return False
            self._import_store_snapshot(snap)
            self._set_settings_bulk(
                {
                    "auto_save_texts": "1",
                    "auto_save_layout": "1",
                }
            )
            self._write_storage_locator()
            return True

        if same_fmt and same_path and raw_path == self.custom_storage_path:
            if not self._ensure_storage_initialized():
                return False
            self._write_storage_locator()
            return True

        msg_lines = []
        if not same_fmt:
            msg_lines.append(f"保存形式を .{self.storage_format} から .{fmt_clean} に変更します。")
        if not same_path:
            msg_lines.append(f"保存先を以下に変更します:\n{target_path}")
        msg_lines.append("\n現在の設定・履歴・プリセットを引き継ぎますか？")

        migrate = ModernDialog.ask_yes_no(
            self.root,
            "保存設定の変更確認",
            "\n".join(msg_lines),
            confirm_text="引き継いで変更",
            cancel_text="変更しない",
        )
        if not migrate:
            return False

        old_storage_path = self.storage_path
        old_fmt = self.storage_format
        snap = self._export_current_store_snapshot()
        self.storage_format = fmt_clean
        self.custom_storage_path = raw_path
        self.storage_path = target_path
        if fmt_clean == "json":
            self._json_store_corrupted = False
        if not self._ensure_storage_initialized():
            return False
        self._import_store_snapshot(snap)
        self._write_storage_locator()
        self._set_settings_bulk(
            {
                "storage_format": self.storage_format,
                "custom_storage_path": self.custom_storage_path,
            }
        )

        if self._verify_store_integrity(self.storage_format, self.storage_path, snap):
            self._dispose_migrated_old_storage(old_storage_path, old_fmt)

        return True

    def _load_settings(self):
        if self.storage_consent_granted:
            saved_fmt = self._get_setting("storage_format", self.storage_format)
            self.storage_format = self._normalize_storage_format(saved_fmt)
            saved_custom = self._sanitize_storage_path(
                self._get_setting("custom_storage_path", self.custom_storage_path)
            )
            self.custom_storage_path = saved_custom
            resolved = self._resolve_storage_file_path(
                self.storage_format, self.custom_storage_path
            )
            self.storage_path = (
                resolved
                if not is_temp_path(resolved)
                else self._default_file_for_format(
                    self.storage_format, self.default_settings_dir
                )
            )
            self._ensure_storage_initialized()

        self.exec_option_enabled = self._get_setting("exec_option_enabled", "0") == "1"
        raw_exe = self._get_setting("exec_program_path", "")
        self.exec_program_path = "" if is_temp_path(raw_exe) else raw_exe
        self.exec_extra_args = self._get_setting("exec_extra_args", "")

        self.backup_enabled = (
            self._get_setting("backup_enabled", self.DEFAULT_BACKUP_ENABLED) == "1"
        )
        raw_bk_dir = self._get_setting("backup_dir_path", "")
        self.backup_dir_path = "" if is_temp_path(raw_bk_dir) else raw_bk_dir
        bk_gens_str = self._get_setting("backup_max_gens", self.DEFAULT_BACKUP_MAX_GENS)
        self.backup_max_gens = (
            int(bk_gens_str) if bk_gens_str.isdigit() else int(self.DEFAULT_BACKUP_MAX_GENS)
        )

        self.beginner_mode = (
            self._get_setting("beginner_mode_enabled", self.DEFAULT_BEGINNER_MODE) == "1"
        )
        self.demo_completed_once = (
            self._get_setting("demo_completed_once", self.DEFAULT_DEMO_COMPLETED_ONCE) == "1"
        )

        self.regex_enabled = (
            self._get_setting("regex_enabled", self.DEFAULT_REGEX_ENABLED) == "1"
        )
        self.regex_mode = regex_mode_to_key(
            self._get_setting("regex_mode", self.DEFAULT_REGEX_MODE)
        )
        self.regex_multiline = (
            self._get_setting("regex_multiline", self.DEFAULT_REGEX_MULTILINE) == "1"
        )
        self.regex_dotall = (
            self._get_setting("regex_dotall", self.DEFAULT_REGEX_DOTALL) == "1"
        )
        self.regex_ignorecase = (
            self._get_setting("regex_ignorecase", self.DEFAULT_REGEX_IGNORECASE) == "1"
        )

        raw_syn_ext = self._get_setting(
            "syntax_ext_file_path", self.DEFAULT_SYNTAX_EXT_PATH
        )
        self.syntax_ext_file_path = "" if is_temp_path(raw_syn_ext) else raw_syn_ext
        merged_specs, _ = load_merged_syntax_specs(self.syntax_ext_file_path)
        self.active_syntax_specs = merged_specs

        self.syntax_highlight_enabled = (
            self._get_setting("syntax_highlight_enabled", self.DEFAULT_SYNTAX_ENABLED) == "1"
        )
        saved_lang = self._get_setting("syntax_language", self.DEFAULT_SYNTAX_LANG)
        self.syntax_language = (
            saved_lang
            if saved_lang in self.active_syntax_specs
            else next(iter(self.active_syntax_specs.keys()), self.DEFAULT_SYNTAX_LANG)
        )

        self.special_glyph_enabled = (
            self._get_setting("special_glyph_enabled", self.DEFAULT_SPECIAL_GLYPH_ENABLED) == "1"
        )
        self.entity_convert_enabled = (
            self._get_setting("entity_convert_enabled", self.DEFAULT_ENTITY_CONVERT_ENABLED) == "1"
        )
        fs_str = self._get_setting("editor_font_size", str(self.DEFAULT_EDITOR_FONT_SIZE))
        if fs_str.isdigit() and 8 <= int(fs_str) <= 24:
            self.editor_font_size = int(fs_str)
        else:
            self.editor_font_size = self.DEFAULT_EDITOR_FONT_SIZE

        self.preview_before_replace = (
            self._get_setting("preview_before_replace", self.DEFAULT_PREVIEW_BEFORE_REPLACE) == "1"
        )
        self.confirm_search = (
            self._get_setting("confirm_search", self.DEFAULT_CONFIRM_SEARCH) == "1"
        )
        self.confirm_replace = (
            self._get_setting("confirm_replace", self.DEFAULT_CONFIRM_REPLACE) == "1"
        )
        self.sync_text_scroll = (
            self._get_setting("sync_text_scroll", self.DEFAULT_SYNC_TEXT_SCROLL) == "1"
        )
        z_mode = self._get_setting("zero_row_mode", self.DEFAULT_ZERO_ROW_MODE)
        self.zero_row_mode = z_mode if z_mode in self.ZERO_ROW_OPTIONS else self.DEFAULT_ZERO_ROW_MODE

        h_lim_str = self._get_setting("history_limit", self.DEFAULT_HISTORY_LIMIT)
        self.history_limit = (
            max(1, int(h_lim_str)) if h_lim_str.isdigit() else int(self.DEFAULT_HISTORY_LIMIT)
        )

        self.auto_sizer_var.set(
            self._get_setting("auto_sizer_enabled", self.DEFAULT_AUTO_SIZER) == "1"
        )
        default_auto = "1" if self.storage_consent_granted else "0"
        self.auto_save_texts_var.set(
            self._get_setting("auto_save_texts", default_auto) == "1"
        )
        self.auto_save_layout_var.set(
            self._get_setting("auto_save_layout", default_auto) == "1"
        )

        dates_on = self._get_setting("preserve_dates_enabled", self.DEFAULT_PRESERVE_DATES) == "1"
        mtime_on = self._get_setting("preserve_mtime_enabled", self.DEFAULT_PRESERVE_MTIME) == "1"
        ctime_on = self._get_setting("preserve_ctime_enabled", self.DEFAULT_PRESERVE_CTIME) == "1"
        atime_on = self._get_setting("preserve_atime_enabled", self.DEFAULT_PRESERVE_ATIME) == "1"
        if not dates_on:
            self.preserve_dates_var.set(False)
            self.preserve_mtime_var.set(False)
            self.preserve_ctime_var.set(False)
            self.preserve_atime_var.set(False)
        else:
            any_sub = bool(mtime_on or ctime_on or atime_on)
            self.preserve_dates_var.set(any_sub)
            self.preserve_mtime_var.set(mtime_on if any_sub else False)
            self.preserve_ctime_var.set(ctime_on if any_sub else False)
            self.preserve_atime_var.set(atime_on if any_sub else False)

        saved_cols = self._get_setting("visible_columns", "")
        if saved_cols:
            valid_keys = {col[0] for col in self.ALL_COLUMNS}
            parsed = [c for c in saved_cols.split(",") if c in valid_keys]
            if parsed:
                self.visible_columns = parsed
        self.saved_col_widths = {
            "#0": self.DEFAULT_COL_WIDTH_CHECK,
            **{col[0]: col[2] for col in self.ALL_COLUMNS},
        }
        all_col_keys = ["#0"] + [col[0] for col in self.ALL_COLUMNS]
        for cid in all_col_keys:
            w_str = self._get_setting(f"col_width_{cid}", "")
            if w_str.isdigit():
                w_val = int(w_str)
                if 24 <= w_val <= 2000:
                    self.saved_col_widths[cid] = w_val

    def _restore_ui_state(self):
        if self.auto_save_texts_var.get():
            saved_before = self._get_setting("before_text", "")
            if saved_before:
                self.before_text.insert("1.0", saved_before)
            saved_after = self._get_setting("after_text", "")
            if saved_after:
                self.after_text.insert("1.0", saved_after)
        self.before_text.edit_reset()
        self.before_text.edit_modified(False)
        self.after_text.edit_reset()
        self.after_text.edit_modified(False)

        should_zoom = (
            True
            if self.is_first_run
            else (
                self.auto_save_layout_var.get()
                and self._get_setting("window_zoomed", "0") == "1"
            )
        )

        if self.auto_save_layout_var.get():
            saved_dir = self._get_setting("last_dir", "")
            if saved_dir and not is_temp_path(saved_dir):
                self.dir_var.set(saved_dir)

            saved_sub = self._get_setting("sub_enabled", self.DEFAULT_SUB_ENABLED)
            self.sub_var.set(saved_sub == "1")

            saved_filter = self._get_setting("last_filter", self.DEFAULT_FILTER)
            if saved_filter:
                self.filter_var.set(saved_filter)

            saved_exclude = self._get_setting("last_exclude", self.DEFAULT_EXCLUDE)
            self.exclude_var.set(saved_exclude)

            saved_enc = self._get_setting("last_encoding", self.DEFAULT_ENCODING)
            if saved_enc in self.ENCODING_OPTIONS:
                self.encoding_var.set(saved_enc)

            saved_nl = self._get_setting("last_newline", self.DEFAULT_NEWLINE)
            if saved_nl in self.NEWLINE_OPTIONS:
                self.newline_var.set(saved_nl)

            saved_geom = self._get_setting("window_geometry", self.DEFAULT_WINDOW_GEOMETRY)
            if saved_geom and not should_zoom:
                try:
                    size_part, *pos_parts = saved_geom.split("+")
                    w_str, h_str = size_part.split("x")
                    win_w = max(860, int(w_str))
                    win_h = max(640, int(h_str))
                    if len(pos_parts) == 2:
                        pos_x = int(pos_parts[0])
                        pos_y = int(pos_parts[1])
                        scr_w = self.root.winfo_screenwidth()
                        scr_h = self.root.winfo_screenheight()
                        if -50 <= pos_x <= scr_w - 150 and 0 <= pos_y <= scr_h - 150:
                            self.root.geometry(f"{win_w}x{win_h}+{pos_x}+{pos_y}")
                        else:
                            self.root.geometry(f"{win_w}x{win_h}")
                    else:
                        self.root.geometry(f"{win_w}x{win_h}")
                except (ValueError, tk.TclError):
                    pass

        if should_zoom:
            try:
                self.root.state("zoomed")
            except tk.TclError:
                pass

        self._apply_app_icon()
        self._safe_ui_after(200, self._restore_sashes_and_columns)

    def _restore_sashes_and_columns(self):
        if not self._is_ui_alive():
            return
        try:
            self.root.update_idletasks()
        except tk.TclError:
            return
        self._apply_saved_column_widths()
        self._auto_fit_column_widths()
        self._update_column_dividers()

        if self.auto_save_layout_var.get():
            v_sash = self._get_setting("right_paned_sash", self.DEFAULT_RIGHT_PANED_SASH)
            paned_h = self.right_paned.winfo_height()
            if v_sash.isdigit() and paned_h > 160:
                y_pos = max(80, min(int(v_sash), paned_h - 80))
                try:
                    self.right_paned.sash_place(0, 0, y_pos)
                except tk.TclError:
                    pass

        self._apply_auto_sizer("equal", force=True)
        self._safe_ui_after(0, self._apply_app_icon)

    def _get_setting(self, key: str, default: str = "") -> str:
        if not self.storage_consent_granted:
            return self._mem_settings.get(key, default)
        if self.storage_format == "json":
            store = self._read_json_store()
            return str(store["settings"].get(key, default))
        try:
            with sqlite3.connect(self.storage_path) as conn:
                cur = conn.execute("SELECT value FROM settings WHERE key = ?", (key,))
                row = cur.fetchone()
                return row[0] if row else default
        except sqlite3.Error:
            return default

    def _set_setting(self, key: str, value: str):
        self._set_settings_bulk({key: value})

    def _set_settings_bulk(self, items: dict[str, str]):
        if not items:
            return
        for k, v in items.items():
            self._mem_settings[k] = str(v)

        if not self.storage_consent_granted:
            return

        if self.storage_format == "json":
            if self._json_store_corrupted:
                return
            store = self._read_json_store()
            for k, v in items.items():
                store["settings"][k] = str(v)
            self._write_json_store(store)
            return

        if not self._ensure_storage_initialized():
            return
        try:
            with sqlite3.connect(self.storage_path) as conn:
                conn.executemany(
                    "INSERT OR REPLACE INTO settings (key, value) VALUES (?, ?)",
                    [(k, str(v)) for k, v in items.items()],
                )
                conn.commit()
        except (OSError, sqlite3.Error) as exc:
            self._fallback_storage_to_user_or_memory(self.storage_path, str(exc))

    def _add_history(self, category: str, item: str, limit: int | None = None, strip_ws: bool = True):
        max_items = max(1, limit if limit is not None else self.history_limit)
        val = item.strip() if strip_ws else item
        if not val:
            return
        if category == "dir" and is_temp_path(val):
            return
        now_ts = datetime.datetime.now().timestamp()

        rows = [(it, ts) for it, ts in self._mem_history.get(category, []) if it != val]
        rows.append((val, now_ts))
        rows.sort(key=lambda r: r[1], reverse=True)
        self._mem_history[category] = rows[:max_items]

        if not self.storage_consent_granted or not self.auto_save_layout_var.get():
            return

        if self.storage_format == "json":
            if self._json_store_corrupted:
                return
            store = self._read_json_store()
            cat_rows = [
                ent for ent in store["history"].get(category, []) if str(ent.get("item", "")) != val
            ]
            cat_rows.append({"item": val, "updated_at": now_ts})
            cat_rows.sort(key=lambda r: float(r.get("updated_at", 0.0)), reverse=True)
            store["history"][category] = cat_rows[:max_items]
            self._write_json_store(store)
            return

        if not self._ensure_storage_initialized():
            return
        try:
            with sqlite3.connect(self.storage_path) as conn:
                conn.execute(
                    "INSERT OR REPLACE INTO history (category, item, updated_at) VALUES (?, ?, ?)",
                    (category, val, now_ts),
                )
                conn.execute(
                    """
                    DELETE FROM history
                    WHERE category = ? AND item NOT IN (
                        SELECT item FROM history WHERE category = ?
                        ORDER BY updated_at DESC LIMIT ?
                    )
                    """,
                    (category, category, max_items),
                )
                conn.commit()
        except (OSError, sqlite3.Error) as exc:
            self._fallback_storage_to_user_or_memory(self.storage_path, str(exc))

    def _get_history(self, category: str, limit: int | None = None) -> list[str]:
        max_items = max(1, limit if limit is not None else self.history_limit)
        if not self.storage_consent_granted or not self.auto_save_layout_var.get():
            rows = sorted(self._mem_history.get(category, []), key=lambda r: r[1], reverse=True)
            items_out = [it for it, _ in rows[:max_items]]
            if category == "dir":
                items_out = [p for p in items_out if not is_temp_path(p)]
            if items_out:
                return items_out
            if not self.storage_consent_granted:
                return []

        if self.storage_format == "json":
            store = self._read_json_store()
            rows = sorted(
                store["history"].get(category, []),
                key=lambda r: float(r.get("updated_at", 0.0)),
                reverse=True,
            )
            items_out = [str(r.get("item", "")) for r in rows[:max_items]]
            return [p for p in items_out if not is_temp_path(p)] if category == "dir" else items_out

        try:
            with sqlite3.connect(self.storage_path) as conn:
                cur = conn.execute(
                    "SELECT item FROM history WHERE category = ? ORDER BY updated_at DESC LIMIT ?",
                    (category, max_items),
                )
                items_out = [row[0] for row in cur.fetchall()]
                return [p for p in items_out if not is_temp_path(p)] if category == "dir" else items_out
        except sqlite3.Error:
            return []

    def _save_preset_to_db(
        self,
        name: str,
        before_str: str,
        after_str: str,
        preserve_dates: bool = False,
        preserve_mtime: bool = False,
        preserve_ctime: bool = False,
        preserve_atime: bool = False,
    ):
        eff_m, eff_c, eff_a = self._get_effective_date_flags()
        if not preserve_dates:
            eff_m = eff_c = eff_a = False
        else:
            eff_m = bool(preserve_mtime)
            eff_c = bool(preserve_ctime)
            eff_a = bool(preserve_atime)
            if not (eff_m or eff_c or eff_a):
                preserve_dates = False

        now_ts = datetime.datetime.now().timestamp()
        pd_val = "1" if preserve_dates else "0"
        pm_val = "1" if eff_m else "0"
        pc_val = "1" if eff_c else "0"
        pa_val = "1" if eff_a else "0"

        self._mem_presets[name] = {
            "before_text": before_str,
            "after_text": after_str,
            "preserve_dates": pd_val,
            "preserve_mtime": pm_val,
            "preserve_ctime": pc_val,
            "preserve_atime": pa_val,
            "updated_at": now_ts,
        }

        if not self.storage_consent_granted:
            return

        if self.storage_format == "json":
            if self._json_store_corrupted:
                return
            store = self._read_json_store()
            store["presets"][name] = dict(self._mem_presets[name])
            self._write_json_store(store)
            return

        if not self._ensure_storage_initialized():
            return
        try:
            with sqlite3.connect(self.storage_path) as conn:
                conn.execute(
                    """
                    INSERT OR REPLACE INTO presets
                    (name, before_text, after_text, preserve_dates, preserve_mtime, preserve_ctime, preserve_atime, updated_at)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    (name, before_str, after_str, pd_val, pm_val, pc_val, pa_val, now_ts),
                )
                conn.commit()
        except (OSError, sqlite3.Error) as exc:
            self._fallback_storage_to_user_or_memory(self.storage_path, str(exc))

    def _get_presets(self) -> list[dict]:
        if not self.storage_consent_granted:
            items = sorted(self._mem_presets.items(), key=lambda kv: kv[1]["updated_at"], reverse=True)
            return [
                {
                    "name": k,
                    "before_text": v.get("before_text", ""),
                    "after_text": v.get("after_text", ""),
                    "preserve_dates": v.get("preserve_dates", "0") == "1",
                    "preserve_mtime": v.get("preserve_mtime", "0") == "1",
                    "preserve_ctime": v.get("preserve_ctime", "0") == "1",
                    "preserve_atime": v.get("preserve_atime", "0") == "1",
                }
                for k, v in items
            ]

        if self.storage_format == "json":
            store = self._read_json_store()
            items = sorted(
                store["presets"].items(),
                key=lambda kv: float(kv[1].get("updated_at", 0.0)),
                reverse=True,
            )
            return [
                {
                    "name": k,
                    "before_text": str(v.get("before_text", "")),
                    "after_text": str(v.get("after_text", "")),
                    "preserve_dates": str(v.get("preserve_dates", "0")) == "1",
                    "preserve_mtime": str(v.get("preserve_mtime", "0")) == "1",
                    "preserve_ctime": str(v.get("preserve_ctime", "0")) == "1",
                    "preserve_atime": str(v.get("preserve_atime", "0")) == "1",
                }
                for k, v in items
            ]

        self._ensure_storage_initialized()
        try:
            with sqlite3.connect(self.storage_path) as conn:
                cur = conn.execute(
                    "SELECT name, before_text, after_text, preserve_dates, preserve_mtime, preserve_ctime, preserve_atime "
                    "FROM presets ORDER BY updated_at DESC"
                )
                return [
                    {
                        "name": r[0],
                        "before_text": r[1],
                        "after_text": r[2],
                        "preserve_dates": str(r[3]) == "1",
                        "preserve_mtime": str(r[4]) == "1",
                        "preserve_ctime": str(r[5]) == "1",
                        "preserve_atime": str(r[6]) == "1",
                    }
                    for r in cur.fetchall()
                ]
        except sqlite3.Error:
            return []

    def _delete_preset_from_db(self, name: str):
        self._mem_presets.pop(name, None)
        if not self.storage_consent_granted:
            return

        if self.storage_format == "json":
            if self._json_store_corrupted:
                return
            store = self._read_json_store()
            store["presets"].pop(name, None)
            self._write_json_store(store)
            return

        try:
            with sqlite3.connect(self.storage_path) as conn:
                conn.execute("DELETE FROM presets WHERE name = ?", (name,))
                conn.commit()
        except sqlite3.Error:
            pass

    def _apply_saved_column_widths(self):
        for cid, w_val in self.saved_col_widths.items():
            try:
                self.tree.column(cid, width=w_val)
            except tk.TclError:
                pass

    def _auto_fit_column_widths(self):
        if not hasattr(self, "tree") or not self._is_ui_alive():
            return
        try:
            self.tree.update_idletasks()
            avail_w = self.tree.winfo_width()
            if avail_w < 120:
                avail_w = max(520, self.root.winfo_width() - 320)
        except tk.TclError:
            return

        check_w = self.DEFAULT_COL_WIDTH_CHECK
        try:
            self.tree.column("#0", width=check_w)
            self.saved_col_widths["#0"] = check_w
        except tk.TclError:
            pass

        disp_cols = [c for c in self.visible_columns if c]
        if not disp_cols:
            return

        usable_w = max(240, avail_w - check_w)
        weight_map = {
            "status": 0.85,
            "filename": 1.65,
            "path": 2.9,
            "count": 0.8,
            "encoding": 1.15,
            "newline": 0.95,
        }
        min_map = {
            "status": 64,
            "filename": 120,
            "path": 160,
            "count": 62,
            "encoding": 88,
            "newline": 76,
        }

        weights = [weight_map.get(c, 1.0) for c in disp_cols]
        w_sum = sum(weights) or float(len(disp_cols))

        raw_widths = [
            max(min_map.get(c, 68), int(round(usable_w * (wt / w_sum))))
            for c, wt in zip(disp_cols, weights)
        ]
        diff = usable_w - sum(raw_widths)
        if disp_cols:
            target_idx = disp_cols.index("path") if "path" in disp_cols else len(disp_cols) - 1
            raw_widths[target_idx] = max(
                min_map.get(disp_cols[target_idx], 68), raw_widths[target_idx] + diff
            )

        for cid, w_val in zip(disp_cols, raw_widths):
            try:
                self.tree.column(cid, width=w_val)
                self.saved_col_widths[cid] = w_val
            except tk.TclError:
                pass

    def _capture_current_column_widths(self) -> dict[str, str]:
        result: dict[str, str] = {}
        all_col_keys = ["#0"] + [col[0] for col in self.ALL_COLUMNS]
        for cid in all_col_keys:
            try:
                w = int(self.tree.column(cid, "width"))
                if 24 <= w <= 2000:
                    self.saved_col_widths[cid] = w
                    result[f"col_width_{cid}"] = str(w)
            except tk.TclError:
                pass
        return result

    def _schedule_save_texts(self):
        if self._is_loading_ui or not self.auto_save_texts_var.get():
            return
        if self._text_save_after_id is not None:
            try:
                self.root.after_cancel(self._text_save_after_id)
            except tk.TclError:
                pass
        self._text_save_after_id = self._safe_ui_after(450, self._save_texts_now)

    def _save_texts_now(self):
        self._text_save_after_id = None
        if not self.auto_save_texts_var.get() or not self._is_ui_alive():
            return
        try:
            before_val = self.before_text.get("1.0", "end-1c")
            after_val = self.after_text.get("1.0", "end-1c")
        except tk.TclError:
            return
        self._set_settings_bulk(
            {
                "before_text": before_val,
                "after_text": after_val,
            }
        )

    def _schedule_save_layout(self):
        if self._is_loading_ui:
            return
        if self._layout_save_after_id is not None:
            try:
                self.root.after_cancel(self._layout_save_after_id)
            except tk.TclError:
                pass
        self._layout_save_after_id = self._safe_ui_after(500, self._save_all_ui_state_now)

    def _save_all_ui_state_now(self):
        self._layout_save_after_id = None
        if not self._is_ui_alive():
            return
        safe_custom_path = self._sanitize_storage_path(self.custom_storage_path)
        safe_backup_dir = "" if is_temp_path(self.backup_dir_path) else self.backup_dir_path
        safe_syn_ext = "" if is_temp_path(self.syntax_ext_file_path) else self.syntax_ext_file_path
        raw_last_dir = self.dir_var.get().strip()
        safe_last_dir = "" if (not raw_last_dir or is_temp_path(raw_last_dir)) else raw_last_dir

        eff_m, eff_c, eff_a = self._get_effective_date_flags()
        dates_enabled = bool(self.preserve_dates_var.get() and (eff_m or eff_c or eff_a))

        try:
            b_txt = self.before_text.get("1.0", "end-1c")
            a_txt = self.after_text.get("1.0", "end-1c")
        except tk.TclError:
            b_txt = ""
            a_txt = ""

        data: dict[str, str] = {
            "storage_format": self.storage_format,
            "custom_storage_path": safe_custom_path,
            "auto_save_texts": "1" if self.auto_save_texts_var.get() else "0",
            "auto_save_layout": "1" if self.auto_save_layout_var.get() else "0",
            "preserve_dates_enabled": "1" if dates_enabled else "0",
            "preserve_mtime_enabled": "1" if eff_m else "0",
            "preserve_ctime_enabled": "1" if eff_c else "0",
            "preserve_atime_enabled": "1" if eff_a else "0",
            "preview_before_replace": "1" if self.preview_before_replace else "0",
            "confirm_search": "1" if self.confirm_search else "0",
            "confirm_replace": "1" if self.confirm_replace else "0",
            "sync_text_scroll": "1" if self.sync_text_scroll else "0",
            "zero_row_mode": self.zero_row_mode,
            "history_limit": str(self.history_limit),
            "backup_enabled": "1" if self.backup_enabled else "0",
            "backup_dir_path": safe_backup_dir,
            "backup_max_gens": str(self.backup_max_gens),
            "beginner_mode_enabled": "1" if self.beginner_mode else "0",
            "demo_completed_once": "1" if self.demo_completed_once else "0",
            "regex_enabled": "1" if self.regex_enabled else "0",
            "regex_mode": regex_mode_to_key(self.regex_mode),
            "regex_multiline": "1" if self.regex_multiline else "0",
            "regex_dotall": "1" if self.regex_dotall else "0",
            "regex_ignorecase": "1" if self.regex_ignorecase else "0",
            "syntax_highlight_enabled": "1" if self.syntax_highlight_enabled else "0",
            "syntax_language": self.syntax_language,
            "syntax_ext_file_path": safe_syn_ext,
            "special_glyph_enabled": "1" if self.special_glyph_enabled else "0",
            "entity_convert_enabled": "1" if self.entity_convert_enabled else "0",
            "editor_font_size": str(self.editor_font_size),
        }

        if self.auto_save_texts_var.get():
            data["before_text"] = b_txt
            data["after_text"] = a_txt

        if self.auto_save_layout_var.get():
            data.update(
                {
                    "last_dir": safe_last_dir,
                    "sub_enabled": "1" if self.sub_var.get() else "0",
                    "last_filter": self.filter_var.get().strip(),
                    "last_exclude": self.exclude_var.get().strip(),
                    "last_encoding": self.encoding_var.get(),
                    "last_newline": self.newline_var.get(),
                    "visible_columns": ",".join(self.visible_columns),
                    "auto_sizer_enabled": "1" if self.auto_sizer_var.get() else "0",
                }
            )
            data.update(self._capture_current_column_widths())

            try:
                _, v_y = self.right_paned.sash_coord(0)
                if v_y > 40:
                    data["right_paned_sash"] = str(v_y)
            except tk.TclError:
                pass

            try:
                is_zoomed = self.root.state() == "zoomed"
                data["window_zoomed"] = "1" if is_zoomed else "0"
                if not is_zoomed:
                    data["window_geometry"] = self.root.geometry()
            except tk.TclError:
                pass

        self._set_settings_bulk(data)
        if self.storage_consent_granted:
            self._write_storage_locator()

    def _load_history_to_combos(self):
        dir_hist = self._get_history("dir")
        self.dir_field.set_values(dir_hist)

        filter_hist = self._get_history("filter")
        merged_filters = list(dict.fromkeys(filter_hist + self.WEB_FILTER_PRESETS))
        self.filter_field.set_values(merged_filters)

        exclude_hist = self._get_history("exclude")
        merged_excludes = list(dict.fromkeys(exclude_hist + self.EXCLUDE_PRESETS))
        self.exclude_field.set_values(merged_excludes)

    def _get_effective_date_flags(self) -> tuple[bool, bool, bool]:
        if not self.preserve_dates_var.get():
            return False, False, False
        return (
            bool(self.preserve_mtime_var.get()),
            bool(self.preserve_ctime_var.get()),
            bool(self.preserve_atime_var.get()),
        )

    def _get_date_mode_summary(self) -> str:
        if not self.preserve_dates_var.get():
            return "日付保持: オフ"
        eff_m, eff_c, eff_a = self._get_effective_date_flags()
        parts: list[str] = []
        if eff_m:
            parts.append("更新日時")
        if eff_c:
            parts.append("作成日時")
        if eff_a:
            parts.append("アクセス日時")
        if not parts:
            return "日付保持: 対象なし"
        return "日付保持: " + " ＋ ".join(parts)

    def _ask_date_preservation_scope(self) -> tuple[bool, bool, bool] | None:
        dlg = tk.Toplevel(self.root)
        dlg.title("日付保持の範囲選択")
        dlg.geometry("395x265")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        mtime_v = tk.BooleanVar(value=True)
        ctime_v = tk.BooleanVar(value=True)
        atime_v = tk.BooleanVar(value=False)
        confirmed = {"ok": False}

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=20, pady=16)
        frame.pack(fill=tk.BOTH, expand=True)

        tk.Label(
            frame,
            text="どの項目の日時を保持しますか？",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 4))

        tk.Label(
            frame,
            text="ファイルの操作履歴(作成・更新・アクセス日時)を保持したい際に使う設定です。",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=("Meiryo UI", 8),
        ).pack(anchor="w", pady=(0, 10))

        ModernCheckbutton(
            frame,
            text="更新日時を保持する",
            variable=mtime_v,
            bg_outer=self.BG_CARD,
            font=("Meiryo UI", 9),
        ).pack(fill=tk.X, pady=(0, 4))

        ModernCheckbutton(
            frame,
            text="作成日時を保持する",
            variable=ctime_v,
            bg_outer=self.BG_CARD,
            font=("Meiryo UI", 9),
        ).pack(fill=tk.X, pady=(0, 4))

        ModernCheckbutton(
            frame,
            text="アクセス日時を保持する",
            variable=atime_v,
            bg_outer=self.BG_CARD,
            font=("Meiryo UI", 9),
        ).pack(fill=tk.X, pady=(0, 12))

        def on_ok():
            if not mtime_v.get() and not ctime_v.get() and not atime_v.get():
                ModernDialog.show_warning(
                    dlg, "確認", "少なくとも1つの日付項目を選択してください。"
                )
                return
            confirmed["ok"] = True
            dlg.destroy()

        def on_cancel():
            confirmed["ok"] = False
            dlg.destroy()

        btn_row = tk.Frame(frame, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X, side=tk.BOTTOM)

        RoundedButton(
            btn_row,
            text="キャンセル",
            command=on_cancel,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=86,
            height=28,
            radius=7,
        ).pack(side=tk.RIGHT, padx=(6, 0))

        RoundedButton(
            btn_row,
            text="OK",
            command=on_ok,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=82,
            height=28,
            radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT)

        dlg.bind("<Return>", lambda _e: on_ok())
        dlg.bind("<Escape>", lambda _e: on_cancel())
        dlg.protocol("WM_DELETE_WINDOW", on_cancel)

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        self.root.wait_window(dlg)

        if not confirmed["ok"]:
            return None
        return bool(mtime_v.get()), bool(ctime_v.get()), bool(atime_v.get())

    def _on_toggle_preserve_dates_sidebar(self):
        if self._is_loading_ui:
            return
        if not self.preserve_dates_var.get():
            self.preserve_mtime_var.set(False)
            self.preserve_ctime_var.set(False)
            self.preserve_atime_var.set(False)
            self._schedule_save_layout()
            self.status_msg_var.set(self._get_date_mode_summary())
            return

        chosen = self._ask_date_preservation_scope()
        self._is_loading_ui = True
        try:
            if chosen is None:
                self.preserve_dates_var.set(False)
                self.preserve_mtime_var.set(False)
                self.preserve_ctime_var.set(False)
                self.preserve_atime_var.set(False)
            else:
                eff_m, eff_c, eff_a = chosen
                any_on = bool(eff_m or eff_c or eff_a)
                self.preserve_dates_var.set(any_on)
                self.preserve_mtime_var.set(eff_m if any_on else False)
                self.preserve_ctime_var.set(eff_c if any_on else False)
                self.preserve_atime_var.set(eff_a if any_on else False)
        finally:
            self._is_loading_ui = False

        self._schedule_save_layout()
        self.status_msg_var.set(self._get_date_mode_summary())

    def _sync_yview_from(self, source_txt: tk.Text, target_txt: tk.Text, target_sb: ModernScrollbar, first, last):
        target_sb.set(first, last)
        if not self.sync_text_scroll or self._is_syncing_scroll:
            return
        self._is_syncing_scroll = True
        try:
            target_txt.yview_moveto(first)
        except tk.TclError:
            pass
        finally:
            self._is_syncing_scroll = False

    def _sync_xview_from(self, source_txt: tk.Text, target_txt: tk.Text, target_sb: ModernScrollbar, first, last):
        target_sb.set(first, last)
        if not self.sync_text_scroll or self._is_syncing_scroll:
            return
        self._is_syncing_scroll = True
        try:
            target_txt.xview_moveto(first)
        except tk.TclError:
            pass
        finally:
            self._is_syncing_scroll = False

    def _apply_editor_font_size(self):
        for w in (getattr(self, "before_text", None), getattr(self, "after_text", None)):
            if isinstance(w, tk.Text):
                w.configure(font=("Meiryo UI", self.editor_font_size))
        self._apply_text_decorations_all()

    def _configure_text_graphical_tags(self, widget: tk.Text):
        emoji_sz = max(9, self.editor_font_size + 1)
        ext_sz = max(8, self.editor_font_size)
        widget.tag_configure(
            "gfx_emoji",
            background="#fef3c7",
            foreground="#b45309",
            font=("Segoe UI Emoji", emoji_sz, "bold"),
        )
        widget.tag_configure(
            "gfx_ext_glyph",
            background="#fce7f3",
            foreground="#be185d",
            font=("Meiryo UI", ext_sz, "bold"),
            underline=True,
        )

    def _apply_graphical_glyphs_to_text(self, widget: tk.Text):
        self._configure_text_graphical_tags(widget)
        for tag in ("gfx_emoji", "gfx_ext_glyph"):
            widget.tag_remove(tag, "1.0", tk.END)

        if not self.special_glyph_enabled:
            return

        content = widget.get("1.0", "end-1c")
        if not content:
            return

        for line_idx, line_text in enumerate(content.split("\n"), start=1):
            for col_idx, ch in enumerate(line_text):
                kind = is_graphical_special_char(ch)
                if kind:
                    tag_name = "gfx_emoji" if kind == "emoji" else "gfx_ext_glyph"
                    widget.tag_add(tag_name, f"{line_idx}.{col_idx}", f"{line_idx}.{col_idx + 1}")
                    widget.tag_raise(tag_name)

    def _apply_syntax_highlight_to_text(self, widget: tk.Text, lang_override: str | None = None):
        lang = lang_override or self.syntax_language
        spec = self.active_syntax_specs.get(lang)
        rules = spec.get("rules", []) if (self.syntax_highlight_enabled and spec) else []

        known_tags: list[str] = []
        for s_obj in self.active_syntax_specs.values():
            for r in s_obj.get("rules", []):
                tname = f"syn_{r['name']}"
                if tname not in known_tags:
                    known_tags.append(tname)

        for tname in known_tags:
            widget.tag_remove(tname, "1.0", tk.END)

        content = widget.get("1.0", "end-1c")
        if not content or not rules:
            return

        for rule in rules:
            tname = f"syn_{rule['name']}"
            kw: dict = {}
            if "fg" in rule:
                kw["foreground"] = rule["fg"]
            if "bg" in rule:
                kw["background"] = rule["bg"]
            if rule.get("bold"):
                kw["font"] = ("Consolas", self.editor_font_size, "bold")
            widget.tag_configure(tname, **kw)

            grp = int(rule.get("group", 0))
            try:
                pattern = re.compile(rule["pattern"])
            except re.error:
                continue

            for m in pattern.finditer(content):
                start_off = m.start(grp)
                end_off = m.end(grp)
                if start_off < 0 or end_off <= start_off:
                    continue
                s_idx = f"1.0+{start_off}c"
                e_idx = f"1.0+{end_off}c"
                widget.tag_add(tname, s_idx, e_idx)

        for tname in known_tags:
            widget.tag_raise(tname)
        if self.special_glyph_enabled:
            for gfx_tag in ("gfx_emoji", "gfx_ext_glyph"):
                widget.tag_raise(gfx_tag)

    def _schedule_text_decorations(self, key: str, widget: tk.Text):
        if key in self._highlight_after_ids:
            try:
                self.root.after_cancel(self._highlight_after_ids[key])
            except tk.TclError:
                pass
        self._highlight_after_ids[key] = self._safe_ui_after(
            30, lambda: self._apply_text_decorations(key, widget)
        )

    def _apply_text_decorations(self, key: str, widget: tk.Text):
        self._highlight_after_ids.pop(key, None)
        try:
            if not self._is_ui_alive() or not widget.winfo_exists():
                return
            self._apply_syntax_highlight_to_text(widget)
            self._apply_graphical_glyphs_to_text(widget)
        except tk.TclError:
            pass

    def _apply_text_decorations_all(self):
        if hasattr(self, "before_text"):
            self._apply_text_decorations("before", self.before_text)
        if hasattr(self, "after_text"):
            self._apply_text_decorations("after", self.after_text)

    def _setup_styles(self):
        style = ttk.Style()
        if "clam" in style.theme_names():
            style.theme_use("clam")

        style.configure(
            "Modern.Horizontal.TProgressbar",
            troughcolor="#e2e8f0",
            background=self.ACCENT_BLUE,
            bordercolor="#e2e8f0",
            lightcolor=self.ACCENT_BLUE,
            darkcolor=self.ACCENT_BLUE,
            thickness=6,
        )

        style.configure(
            "Modern.Treeview",
            background=self.BG_CARD,
            fieldbackground=self.BG_CARD,
            foreground=self.TEXT_MAIN,
            rowheight=30,
            font=("Meiryo UI", 9),
            borderwidth=0,
            relief="flat",
        )
        style.map(
            "Modern.Treeview",
            background=[("selected", "#eff6ff")],
            foreground=[("selected", self.TEXT_MAIN)],
        )

        style.configure(
            "Modern.Treeview.Heading",
            background="#f8fafc",
            foreground="#334155",
            font=("Meiryo UI", 9, "bold"),
            bordercolor=self.DIVIDER_COLOR,
            lightcolor="#f8fafc",
            darkcolor=self.DIVIDER_COLOR,
            relief="flat",
            padding=(8, 6),
        )
        style.map(
            "Modern.Treeview.Heading",
            background=[("active", "#f1f5f9")],
        )

    def _create_checkbox_images(self):
        size = 18
        r = 5
        self.img_checked = tk.PhotoImage(width=size, height=size)
        self.img_unchecked = tk.PhotoImage(width=size, height=size)

        c_un = AntiAliasedCornerCache.get_corners(
            "#ffffff", "#ffffff", "#94a3b8", r, border_width=1.0
        )
        self.img_unchecked.put("#ffffff", to=(0, 0, size, size))
        self.img_unchecked.put("#94a3b8", to=(r, 1, size - r, 2))
        self.img_unchecked.put("#94a3b8", to=(r, size - 2, size - r, size - 1))
        self.img_unchecked.put("#94a3b8", to=(1, r, 2, size - r))
        self.img_unchecked.put("#94a3b8", to=(size - 2, r, size - 1, size - r))
        self.img_unchecked.tk.call(self.img_unchecked, "copy", c_un["nw"], "-to", 1, 1)
        self.img_unchecked.tk.call(self.img_unchecked, "copy", c_un["ne"], "-to", size - 1 - r, 1)
        self.img_unchecked.tk.call(self.img_unchecked, "copy", c_un["sw"], "-to", 1, size - 1 - r)
        self.img_unchecked.tk.call(
            self.img_unchecked, "copy", c_un["se"], "-to", size - 1 - r, size - 1 - r
        )

        f_col = self.ACCENT_BLUE
        c_ch = AntiAliasedCornerCache.get_corners("#ffffff", f_col, f_col, r, border_width=0.0)
        self.img_checked.put("#ffffff", to=(0, 0, size, size))
        self.img_checked.put(f_col, to=(r, 1, size - r, size - 1))
        self.img_checked.put(f_col, to=(1, r, size - 1, size - r))
        self.img_checked.tk.call(self.img_checked, "copy", c_ch["nw"], "-to", 1, 1)
        self.img_checked.tk.call(self.img_checked, "copy", c_ch["ne"], "-to", size - 1 - r, 1)
        self.img_checked.tk.call(self.img_checked, "copy", c_ch["sw"], "-to", 1, size - 1 - r)
        self.img_checked.tk.call(
            self.img_checked, "copy", c_ch["se"], "-to", size - 1 - r, size - 1 - r
        )

        check_color = "#ffffff"
        check_pixels = [
            (4, 9), (4, 10),
            (5, 10), (5, 11),
            (6, 11), (6, 12),
            (7, 10), (7, 11), (7, 12),
            (8, 9), (8, 10),
            (9, 8), (9, 9),
            (10, 7), (10, 8),
            (11, 6), (11, 7),
            (12, 5), (12, 6),
            (13, 4), (13, 5),
        ]
        for x, y in check_pixels:
            self.img_checked.put(check_color, to=(x, y, x + 1, y + 1))

    def _capture_focused_editable(self):
        w = self.root.focus_get()
        if isinstance(w, (tk.Text, tk.Entry)):
            self._last_editable_widget = w

    def _on_toggle_auto_sizer(self):
        enabled = self.auto_sizer_var.get()
        self._set_setting("auto_sizer_enabled", "1" if enabled else "0")
        self._apply_auto_sizer("equal", force=True)

    def _apply_auto_sizer(self, mode: str, force: bool = False):
        total_w = self.text_paned.winfo_width()
        if total_w <= 100:
            return
        if not force and not self.auto_sizer_var.get():
            target_x = int(total_w * self.DEFAULT_TEXT_PANED_RATIO)
        elif mode == "before":
            target_x = int(total_w * 0.65)
        elif mode == "after":
            target_x = int(total_w * 0.35)
        else:
            target_x = int(total_w * self.DEFAULT_TEXT_PANED_RATIO)
        try:
            self.text_paned.sash_place(0, target_x, 0)
        except tk.TclError:
            pass

    @staticmethod
    def _normalize_shortcut_label(accel: str) -> str:
        """ショートカット表記を大文字ベース（Ctrl / Alt / Shift / 英字大文字）へ統一"""
        if not accel:
            return ""
        parts = [p.strip() for p in accel.split("+") if p.strip()]
        special_map = {
            "ctrl": "Ctrl",
            "control": "Ctrl",
            "alt": "Alt",
            "shift": "Shift",
            "esc": "Esc",
            "escape": "Esc",
            "space": "Space",
            "del": "Delete",
            "delete": "Delete",
            "enter": "Enter",
            "return": "Enter",
            "tab": "Tab",
        }
        normalized_parts: list[str] = []
        for p in parts:
            low = p.lower()
            if low in special_map:
                normalized_parts.append(special_map[low])
            elif len(p) == 1 and p.isalpha():
                normalized_parts.append(p.upper())
            else:
                normalized_parts.append(p)
        return "+".join(normalized_parts)

    def _build_menubar(self):
        menus = [
            (
                "ファイル(F)",
                "f",
                [
                    {"label": "新規作業(N)", "accelerator": "Ctrl+N", "command": self.new_process},
                    {"label": "作業ログを書き出す(S)...", "accelerator": "Ctrl+S", "command": self.save_log},
                    {"type": "separator"},
                    {"label": "終了(X)", "accelerator": "Alt+F4", "command": self.on_exit},
                ],
            ),
            (
                "編集(E)",
                "e",
                [
                    {"label": "元に戻す(U)", "accelerator": "Ctrl+Z", "command": self.edit_undo},
                    {"label": "やり直し(R)", "accelerator": "Ctrl+Y", "command": self.edit_redo},
                    {"type": "separator"},
                    {"label": "切り取り(T)", "accelerator": "Ctrl+X", "command": self.edit_cut},
                    {"label": "コピー(C)", "accelerator": "Ctrl+C", "command": self.edit_copy},
                    {"label": "貼り付け(P)", "accelerator": "Ctrl+V", "command": self.edit_paste},
                    {"type": "separator"},
                    {"label": "検索・置換テキストを入れ替え", "command": self.swap_search_replace_texts},
                    {"label": "すべて選択(A)", "accelerator": "Ctrl+A", "command": self.edit_select_all},
                ],
            ),
            (
                "表示(V)",
                "v",
                [
                    {"label": "一覧の表示項目を設定(C)...", "command": self.open_column_settings_dialog},
                    {"label": "列幅を初期値に戻す(W)", "command": self.reset_column_widths},
                    {"type": "separator"},
                    {
                        "type": "checkbutton",
                        "label": "入力中のテキスト枠を自動で広げる(S)",
                        "variable": self.auto_sizer_var,
                        "command": self._on_toggle_auto_sizer,
                    },
                ],
            ),
            (
                "リスト操作(L)",
                "l",
                [
                    {"label": "すべてチェックを入れる", "accelerator": "Ctrl+Shift+A", "command": self.ctx_check_all},
                    {"label": "チェック済みの行をリストから除外", "command": self.ctx_delete_checked},
                    {"label": "チェック状態をすべて反転", "accelerator": "Ctrl+Shift+I", "command": self.ctx_invert_checked},
                    {"type": "separator"},
                    {"label": "すべての行を選択", "accelerator": "Ctrl+A", "command": self.ctx_select_all},
                    {"label": "選択中の行をリストから除外", "accelerator": "Delete", "command": self.ctx_delete_selected},
                    {"label": "行の選択状態を反転", "accelerator": "Ctrl+I", "command": self.ctx_invert_selection},
                    {"type": "separator"},
                    {"label": "選択中の行にチェックを入れる", "accelerator": "Ctrl+Enter", "command": self.ctx_check_selected},
                    {"label": "選択中の行のチェックを外す", "command": self.ctx_uncheck_selected},
                    {"label": "選択中の行のチェックを反転", "accelerator": "Space", "command": self.ctx_invert_selected_check},
                ],
            ),
            (
                "ツール(T)",
                "t",
                [
                    {"label": "対象ファイルを検索(F)", "accelerator": "F5", "command": self.start_search},
                    {
                        "label": "置換前プレビュー(P)",
                        "command": lambda: self.open_replace_preview_dialog(proceed_to_replace=False),
                    },
                    {"label": "一括置換を実行(R)", "accelerator": "Ctrl+R", "command": self.start_replace},
                    {"label": "処理を中断(E)", "accelerator": "Esc", "command": self.request_stop},
                    {"type": "separator"},
                    {"label": "置換プリセット管理...", "command": self.open_preset_dialog},
                    {"label": "バックアップから復元...", "command": self.open_backup_restore_dialog},
                    {"label": "バックアップフォルダを開く", "command": self.open_backup_folder},
                    {"type": "separator"},
                    {"label": "設定(O)...", "command": self.open_exec_option_dialog},
                ],
            ),
            (
                "ヘルプ(H)",
                "",
                [
                    {"label": "操作ガイド(H)", "accelerator": "F1", "command": self.show_help_dialog},
                    {
                        "label": "レクチャーモード",
                        "command": self.start_interactive_demo,
                    },
                    {"type": "separator"},
                    {"label": "このアプリについて(A)", "command": self.show_about_dialog},
                ],
            ),
        ]

        self.custom_menubar = ModernMenuBar(
            self.root,
            menus=menus,
            on_before_open=self._capture_focused_editable,
            bg_bar=self.BG_CARD,
            border_bottom=self.BORDER_SOFT,
            popup_bg_outer=self.BG_APP,
        )

    def _create_big_help_badge(
        self, parent: tk.Widget, topic: str, bg_outer: str | None = None
    ) -> tk.Canvas:
        outer = bg_outer or self.BG_CARD
        badge = tk.Canvas(
            parent,
            width=22,
            height=20,
            bg=outer,
            highlightthickness=0,
            bd=0,
            cursor="hand2",
        )

        def draw_badge(hovered: bool):
            badge.delete("all")
            fill_col = "#2563eb" if hovered else "#eff6ff"
            fg_col = "#ffffff" if hovered else "#1d4ed8"
            bd_col = "#2563eb" if hovered else "#93c5fd"
            draw_smooth_rounded_box(
                badge,
                width=22,
                height=20,
                radius=7,
                bg_outer=outer,
                bg_inner=fill_col,
                border_color=bd_col,
                border_width=1,
                tag="hbadge",
            )
            badge.create_text(
                11,
                10,
                text="？",
                fill=fg_col,
                font=("Meiryo UI", 10, "bold"),
            )

        draw_badge(False)
        badge.bind("<Enter>", lambda _e: draw_badge(True))
        badge.bind("<Leave>", lambda _e: draw_badge(False))
        badge.bind("<ButtonRelease-1>", lambda _e, t=topic: self.show_beginner_guide_dialog(t))
        self._help_badges.append(badge)
        return badge

    def _refresh_beginner_badges(self):
        for badge in self._help_badges:
            try:
                if not badge.winfo_exists():
                    continue
                if self.beginner_mode:
                    badge.pack(side=tk.RIGHT)
                else:
                    badge.pack_forget()
            except tk.TclError:
                pass

    def show_beginner_guide_dialog(self, topic: str):
        guides: dict[str, tuple[str, str]] = {
            "folder": (
                "対象フォルダ・サブフォルダの解説",
                "【対象フォルダ・サブフォルダ】\n"
                "・一括置換を行いたいファイルが入っているフォルダを指定します。\n"
                "  （「参照...」からフォルダを選ぶと履歴にも保存されます）\n"
                "・『サブフォルダも対象にする』にチェックを入れると、指定フォルダの中にある\n"
                "  下位フォルダ内のファイルもまとめて検索・置換対象になります。\n"
                "・大切な本番フォルダをいきなり触る前に、コピーやテスト用フォルダで\n"
                "  『置換前プレビュー』を確認してから実行すると安心です。",
            ),
            "extension": (
                "拡張子（ファイル名フィルタ）の解説",
                "【拡張子（ファイル名フィルタ）】\n"
                "・ファイル名の後ろにつく「.html」「.css」「.txt」などの種類を指定します。\n"
                "・『*.html;*.css;*.js』のようにセミコロン（;）で区切って複数指定できます。\n"
                "  例）*.html;*.htm;*.css;*.js;*.ts;*.json → Web制作ファイルが対象\n"
                "  例）*.txt;*.csv;*.md → メモ・表データ・Markdown文書が対象\n"
                "  例）*.* → 拡張子にかかわらず、すべてのテキスト系ファイルを対象",
            ),
            "exclude": (
                "除外フォルダ・パターンの解説",
                "【除外フォルダ・パターン】\n"
                "・検索・置換から外したいフォルダ名やファイル名をセミコロン（;）区切りで指定します。\n"
                "・既定の『node_modules;.git;.svn;dist;build』では、開発パッケージや\n"
                "  バージョン管理フォルダ、ビルド成果物フォルダを自動でスキップします。\n"
                "・特定フォルダだけ除外したい場合は『test_bak;draft』のように追加できます。",
            ),
            "encoding": (
                "読み込み文字コードの解説",
                "【読み込み文字コード】\n"
                "・文字をコンピューターで保存するためのルールです。\n"
                "・自動判別：UTF-8（BOMあり/なし）、Shift_JIS、EUC-JPを自動で判定します。\n"
                "  （迷ったら「自動判別」のままで問題ありません）\n"
                "・UTF-8 / UTF-8 (BOM付)：Web制作や多くのエディタで標準の文字コードです。\n"
                "  BOM付はExcel等で開いたときの文字化け防止に役立ちます。\n"
                "・Shift_JIS (CP932)：従来のWindowsや古いCSV・HTMLで使われます。\n"
                "  ※ 絵文字や環境依存文字は変換時に警告が出ることがあります。\n"
                "・EUC-JP：UNIX/Linux系や古い環境で使われることがあります。",
            ),
            "newline": (
                "保存時の改行コードの解説",
                "【保存時の改行コード】\n"
                "・行と行の区切り方（改行記号）を保存時にそろえる設定です。\n"
                "・変更しない：元のファイルが持っている改行コードを維持します（普段は推奨）。\n"
                "・CRLF (Windows)：Windowsのメモ帳や一部業務ツールで標準の改行形式です。\n"
                "・LF (Unix/Mac)：Webサーバー、Linux、macOS、モダンなエディタで標準です。\n"
                "・CR (旧Mac)：古い環境向けの改行形式です。",
            ),
            "dates": (
                "ファイルの日付保持の解説",
                "【ファイルの日付保持】\n"
                "・置換でファイルを書き換えたあとに、元のファイル日時を復元する機能です。\n"
                "・更新日時：ファイルの内容が変更された日時を保持します。\n"
                "・作成日時：ファイルが作られた日時を保持します（Windows環境で対応）。\n"
                "・アクセス日時：最後に開かれた・参照された日時を保持します。\n"
                "・『いつ更新されたか』の履歴を残したい場合に便利です。",
            ),
            "backup": (
                "バックアップ・復元の解説",
                "【置換前バックアップと復元】\n"
                "・置換実行前に、元のファイルをバックアップフォルダへ自動保存できます。\n"
                "・世代管理で過去のバックアップを複数世代保持できるため、\n"
                "  「思い通りに直せなかった」「元に戻したい」ときも安心です。\n"
                "・『ツール』→『バックアップから復元...』から世代やファイルを選んで復元できます。",
            ),
        }
        if topic in guides:
            title, body = guides[topic]
            ModernDialog.show_info(self.root, title, body)

    def _show_demo_banner(self, step_title: str, guide_text: str, on_close_cb):
        self._hide_demo_banner()
        banner = tk.Frame(
            self.root,
            bg="#eff6ff",
            highlightbackground="#93c5fd",
            highlightthickness=1,
            padx=12,
            pady=6,
        )
        banner.pack(side=tk.TOP, fill=tk.X, padx=12, pady=(6, 0))
        self._demo_banner = banner

        left_col = tk.Frame(banner, bg="#eff6ff")
        left_col.pack(side=tk.LEFT, fill=tk.X, expand=True)

        tk.Label(
            left_col,
            text=f"【レクチャー中】{step_title}",
            anchor="w",
            bg="#eff6ff",
            fg=self.ACCENT_BLUE,
            font=("Meiryo UI", 9, "bold"),
        ).pack(fill=tk.X)

        tk.Label(
            left_col,
            text=guide_text,
            anchor="w",
            justify=tk.LEFT,
            bg="#eff6ff",
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 8),
        ).pack(fill=tk.X)

        RoundedButton(
            banner,
            text="レクチャー終了",
            command=on_close_cb,
            bg_outer="#eff6ff",
            variant="secondary",
            width=104,
            height=26,
            radius=7,
            font=("Meiryo UI", 8, "bold"),
        ).pack(side=tk.RIGHT, padx=(10, 0))

    def _hide_demo_banner(self):
        banner = getattr(self, "_demo_banner", None)
        if banner is not None:
            try:
                if banner.winfo_exists():
                    banner.destroy()
            except tk.TclError:
                pass
        self._demo_banner = None
        if self._is_ui_alive():
            try:
                self.root.update_idletasks()
            except tk.TclError:
                pass

    @staticmethod
    def _remove_readonly_and_rmtree(target_dir: str):
        if not target_dir or not os.path.exists(target_dir):
            return

        def _handle_remove_readonly(func, path, _exc_info):
            try:
                os.chmod(path, 0o700)
                func(path)
            except OSError:
                pass

        shutil.rmtree(target_dir, onerror=_handle_remove_readonly)

    def _cleanup_demo_backup_data(self):
        """レクチャーモード中に作成された練習用バックアップデータを削除"""
        tracked_dirs = list(getattr(self, "_demo_created_backup_dirs", []) or [])
        demo_bk_dir = getattr(self, "_demo_backup_dir", None)
        demo_temp_dir = getattr(self, "_demo_temp_dir", None)
        prev_bk_dir = getattr(self, "_demo_prev_backup_dir", None)

        if demo_bk_dir:
            tracked_dirs.append(demo_bk_dir)

        seen_targets: set[str] = set()
        for t_path in tracked_dirs:
            if not t_path:
                continue
            norm_t = os.path.normcase(os.path.abspath(t_path))
            if norm_t in seen_targets:
                continue
            seen_targets.add(norm_t)
            if os.path.exists(t_path):
                self._remove_readonly_and_rmtree(t_path)

        if demo_temp_dir and os.path.isdir(demo_temp_dir):
            for root_p, dirs, _ in os.walk(demo_temp_dir, topdown=False):
                for dname in dirs:
                    if self._is_backup_managed_folder_name(dname) or "backup" in dname.lower():
                        self._remove_readonly_and_rmtree(os.path.join(root_p, dname))

        candidate_roots = [
            prev_bk_dir,
            self._get_backup_root_dir(),
            get_user_backup_dir(),
            os.path.normpath(os.path.join(self.app_base_dir, "backups")),
        ]
        seen_roots: set[str] = set()
        for b_root in candidate_roots:
            if not b_root:
                continue
            norm_root = os.path.normcase(os.path.abspath(b_root))
            if norm_root in seen_roots:
                continue
            seen_roots.add(norm_root)
            if not os.path.isdir(b_root):
                continue
            try:
                for dname in os.listdir(b_root):
                    if not self._is_backup_managed_folder_name(dname):
                        continue
                    full_d = os.path.join(b_root, dname)
                    if not os.path.isdir(full_d):
                        continue
                    info = self._parse_backup_info(full_d)
                    memo_str = str(info.get("memo", ""))
                    root_str = str(info.get("search_root", ""))
                    is_demo_bk = (
                        "demo" in dname.lower()
                        or "レクチャー" in memo_str
                        or (demo_temp_dir and os.path.normcase(demo_temp_dir) in os.path.normcase(root_str))
                    )
                    if is_demo_bk:
                        self._remove_readonly_and_rmtree(full_d)
            except OSError:
                pass

        self._demo_created_backup_dirs = []

    def _cleanup_demo_temp_dir(self):
        self._cleanup_demo_backup_data()
        if getattr(self, "_demo_prev_backup_dir", None) is not None:
            self.backup_dir_path = self._demo_prev_backup_dir
            self._demo_prev_backup_dir = None
        if getattr(self, "_demo_prev_backup_enabled", None) is not None:
            self.backup_enabled = self._demo_prev_backup_enabled
            self._demo_prev_backup_enabled = None
        demo_dir = getattr(self, "_demo_temp_dir", None)
        if demo_dir and os.path.isdir(demo_dir):
            self._remove_readonly_and_rmtree(demo_dir)
        self._demo_temp_dir = None
        self._demo_backup_dir = None

    def _clear_demo_screen_state(self, demo_preset_name: str | None = None):
        self._hide_demo_banner()
        if demo_preset_name:
            try:
                self._delete_preset_from_db(demo_preset_name)
            except Exception:
                pass
        try:
            self.dir_var.set("")
            self.before_text.delete("1.0", tk.END)
            self.after_text.delete("1.0", tk.END)
            self.clear_file_list()
            self.before_text.edit_reset()
            self.before_text.edit_modified(False)
            self.after_text.edit_reset()
            self.after_text.edit_modified(False)
            self._refresh_undo_redo_buttons()
            self._apply_text_decorations_all()
        except tk.TclError:
            pass
        self._cleanup_demo_temp_dir()
        self.status_msg_var.set("レクチャーモードを終了し、画面表示・バックアップ・練習データを片付けました")

    def _prepare_demo_sample_dir(self) -> tuple[str, str]:
        self._cleanup_demo_temp_dir()
        base_tmp = tempfile.mkdtemp(prefix="mtr_demo_")
        self._demo_temp_dir = base_tmp
        sample_dir = os.path.join(base_tmp, "sample_site")
        demo_bk_dir = os.path.join(base_tmp, "demo_backups")
        self._demo_backup_dir = demo_bk_dir
        os.makedirs(os.path.join(sample_dir, "pages"), exist_ok=True)
        os.makedirs(os.path.join(sample_dir, "node_modules"), exist_ok=True)
        os.makedirs(demo_bk_dir, exist_ok=True)

        with open(os.path.join(sample_dir, "index.html"), "w", encoding="utf-8", newline="\n") as f:
            f.write(
                "<header>\n"
                "  <h1>旧ブランド名 公式サイト</h1>\n"
                "  <p>お問い合わせ: old@example.com</p>\n"
                "</header>\n"
            )

        with open(
            os.path.join(sample_dir, "pages", "about.html"), "w", encoding="utf-8", newline="\n"
        ) as f:
            f.write(
                "<main>\n"
                "  <h2>旧ブランド名 について</h2>\n"
                "  <p>旧ブランド名はいつも皆さまに支えられています。</p>\n"
                "</main>\n"
            )

        with open(
            os.path.join(sample_dir, "node_modules", "ignored.html"),
            "w",
            encoding="utf-8",
            newline="\n",
        ) as f:
            f.write("<p>旧ブランド名（除外フォルダのため対象外）</p>\n")

        self._demo_prev_backup_dir = self.backup_dir_path
        self._demo_prev_backup_enabled = self.backup_enabled
        self.backup_dir_path = demo_bk_dir
        self.backup_enabled = True
        return sample_dir, demo_bk_dir

    def _ensure_demo_backup_exists(
        self, sample_dir: str, demo_bk_dir: str, search_sample: str, replace_sample: str
    ) -> str:
        """デモ用バックアップ世代が未作成の場合は即座に生成してフォルダパスを返す"""
        os.makedirs(demo_bk_dir, exist_ok=True)
        existing = [
            os.path.join(demo_bk_dir, d)
            for d in os.listdir(demo_bk_dir)
            if self._is_backup_managed_folder_name(d)
            and os.path.isdir(os.path.join(demo_bk_dir, d))
        ]
        if existing:
            existing.sort(key=lambda p: (os.path.getmtime(p), os.path.basename(p)), reverse=True)
            return existing[0]

        run_name = f"{_BACKUP_FOLDER_PREFIX}demo_step"
        backed_records: list[dict] = []
        rel_targets = ["index.html", os.path.join("pages", "about.html")]
        for rel_p in rel_targets:
            fp = os.path.join(sample_dir, rel_p)
            if not os.path.isfile(fp):
                continue
            bk_dest = os.path.join(demo_bk_dir, run_name, rel_p)
            os.makedirs(os.path.dirname(bk_dest), exist_ok=True)
            with open(fp, "r", encoding="utf-8", newline="") as rf:
                cur_txt = rf.read()
            # すでに置換済みの文面からデモ開始前の元テキストへ戻して保存する
            orig_txt = cur_txt.replace(replace_sample, search_sample)
            with open(bk_dest, "w", encoding="utf-8", newline="\n") as bf:
                bf.write(orig_txt)
            backed_records.append(
                {"rel_path": rel_p, "full_path": fp, "count": max(1, orig_txt.count(search_sample))}
            )

        if backed_records:
            self._write_backup_metadata(
                run_folder_name=run_name,
                search_root=sample_dir,
                search_str=search_sample,
                replace_str=replace_sample,
                backed_up_records=backed_up_records,
                stopped=False,
                memo="レクチャーモード練習バックアップ",
                backup_root_override=demo_bk_dir,
                filter_text="*.html",
                exclude_text="node_modules;.git",
                encoding_text="自動判別",
                newline_text="変更しない",
                date_summary=self._get_date_mode_summary(),
            )
        gen_path = os.path.join(demo_bk_dir, run_name)
        if gen_path not in self._demo_created_backup_dirs:
            self._demo_created_backup_dirs.append(gen_path)
        return gen_path

    def _open_demo_backup_restore_dialog(
        self,
        demo_bk_dir: str,
        parent_dlg: tk.Toplevel,
        sample_dir: str | None = None,
        search_sample: str = "旧ブランド名",
        replace_sample: str = "新ブランド名（レクチャー置換済）",
    ):
        os.makedirs(demo_bk_dir, exist_ok=True)
        generations: list[str] = [
            os.path.join(demo_bk_dir, d)
            for d in os.listdir(demo_bk_dir)
            if self._is_backup_managed_folder_name(d)
            and os.path.isdir(os.path.join(demo_bk_dir, d))
        ]
        if not generations and sample_dir:
            gen_path = self._ensure_demo_backup_exists(
                sample_dir, demo_bk_dir, search_sample, replace_sample
            )
            if os.path.isdir(gen_path):
                generations.append(gen_path)

        generations.sort(key=lambda p: (os.path.getmtime(p), os.path.basename(p)), reverse=True)
        if not generations:
            ModernDialog.show_warning(
                parent_dlg,
                "バックアップ未検出",
                f"レクチャー用のバックアップ世代が見つかりませんでした:\n{demo_bk_dir}",
            )
            return

        dlg = tk.Toplevel(parent_dlg)
        dlg.title("バックアップから復元（レクチャー体験）")
        dlg.geometry("700x430")
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(parent_dlg)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=16, pady=14)
        frame.pack(fill=tk.BOTH, expand=True)

        tk.Label(
            frame,
            text="1. 復元するバックアップ世代を選択してください",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 4))

        lb = tk.Listbox(
            frame,
            font=("Meiryo UI", 9),
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            selectbackground="#eff6ff",
            selectforeground=self.ACCENT_BLUE,
            exportselection=False,
            relief=tk.SOLID,
            bd=1,
            height=3,
        )
        lb.pack(fill=tk.X, pady=(0, 8))

        for g_path in generations:
            meta = self._parse_backup_info(g_path)
            dt_str = meta["created_at"] or datetime.datetime.fromtimestamp(
                os.path.getmtime(g_path)
            ).strftime("%Y-%m-%d %H:%M:%S")
            lb.insert(tk.END, f"{os.path.basename(g_path)}  |  {dt_str}  |  {meta['count_text']}")

        tk.Label(
            frame,
            text="2. 復元するファイルを選択して「選択ファイルを復元」を押してください",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=("Meiryo UI", 8),
        ).pack(anchor="w", pady=(0, 2))

        file_lb = tk.Listbox(
            frame,
            font=("Consolas", 9),
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            selectbackground="#eff6ff",
            selectforeground=self.ACCENT_BLUE,
            selectmode=tk.EXTENDED,
            exportselection=False,
            relief=tk.SOLID,
            bd=1,
            height=7,
        )
        file_lb.pack(fill=tk.BOTH, expand=True, pady=(0, 10))

        pairs = self._collect_backup_restore_entries(generations[0])
        for _, dst_p in pairs:
            file_lb.insert(tk.END, dst_p)
        if pairs:
            lb.selection_set(0)
            file_lb.selection_set(0, tk.END)

        def do_demo_restore():
            picked = list(file_lb.curselection())
            target_pairs = [pairs[i] for i in picked if 0 <= i < len(pairs)] or list(pairs)
            restored_paths: list[str] = []
            for src_f, dst_f in target_pairs:
                if os.path.isfile(src_f):
                    os.makedirs(os.path.dirname(dst_f), exist_ok=True)
                    shutil.copy2(src_f, dst_f)
                    restored_paths.append(dst_f)
            self._sync_restored_targets_in_list(restored_paths)
            self.status_msg_var.set(
                f"バックアップから {len(restored_paths)} 件を復元しました（一覧の「状態」を確認）"
            )
            dlg.destroy()
            ModernDialog.show_success(
                parent_dlg,
                "復元体験完了",
                f"{len(restored_paths)} 件のファイルを元の状態へ復元しました。\n"
                "メイン画面の一覧で「状態」が「復元済」に変わったことを確認してください。",
            )

        btn_row = tk.Frame(frame, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X)

        RoundedButton(
            btn_row,
            text="閉じる",
            command=dlg.destroy,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=82,
            height=28,
            radius=7,
        ).pack(side=tk.RIGHT)

        RoundedButton(
            btn_row,
            text="選択ファイルを復元",
            command=do_demo_restore,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=142,
            height=28,
            radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT, padx=(0, 6))

        dlg.update_idletasks()
        px = parent_dlg.winfo_rootx() + (parent_dlg.winfo_width() - dlg.winfo_width()) // 2
        py = parent_dlg.winfo_rooty() + (parent_dlg.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        parent_dlg.lift()
        dlg.lift()
        dlg.focus_force()
        parent_dlg.wait_window(dlg)

    def start_interactive_demo(self, skip_editing_confirm: bool = False):
        if self.is_running:
            ModernDialog.show_warning(
                self.root, "確認", "他の処理を実行中のためレクチャーモードを開始できません。"
            )
            return

        if not skip_editing_confirm and self._has_active_editor_work():
            proceed = ModernDialog.ask_yes_no(
                self.root,
                "入力内容の確認",
                "現在テキスト編集中・入力中の内容があります。\n"
                "レクチャーモードを開始すると、作業中の入力内容は\n"
                "上書き・消去されますが、開始しますか？",
                confirm_text="開始する",
                cancel_text="キャンセル",
                variant="primary",
            )
            if not proceed:
                return

        sample_dir, demo_bk_dir = self._prepare_demo_sample_dir()
        search_sample = "旧ブランド名"
        replace_sample = "新ブランド名（レクチャー置換済）"
        demo_preset_name = "レクチャー練習プリセット"

        dlg = tk.Toplevel(self.root)
        dlg.title("レクチャーモード - 機能網羅ガイド")
        dlg.geometry("590x400")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        step_idx = {"cur": 0}

        steps = [
            (
                "STEP 1 / 7：練習環境と検索・置換条件の入力",
                "パソコンの既存ファイルを傷つけないよう、一時フォルダに練習用HTMLを作成しました。\n\n"
                f"・練習フォルダ: {sample_dir}\n"
                f"・バックアップ先: {demo_bk_dir}\n"
                f"・検索テキスト: 「{search_sample}」\n"
                f"・置換後テキスト: 「{replace_sample}」\n\n"
                "「次へ」を押すと、左側の条件欄と右側のテキスト欄にサンプルが入力されます。",
                "左側「検索対象と条件」と右側「置換テキストの編集」にサンプル条件を入力しました。",
            ),
            (
                "STEP 2 / 7：プリセット保存・読込の体験",
                "よく使う検索・置換テキストの組み合わせは「プリセット」として保存できます。\n\n"
                f"「次へ」を押すと、プリセット「{demo_preset_name}」を保存し、\n"
                "一度テキスト欄を空にしてからプリセットを再読込する動きを体験できます。",
                f"プリセット「{demo_preset_name}」の保存と再読込を体験しました。",
            ),
            (
                "STEP 3 / 7：対象ファイルの検索（サブフォルダ・除外反映）",
                "「次へ」を押すと、対象フォルダとサブフォルダ（pages/about.html）から\n"
                "一致ファイルを抽出し、除外フォルダ（node_modules/ignored.html）を省いた\n"
                "結果を下の「抽出ファイル一覧」に表示します。",
                "抽出ファイル一覧に一致ファイルが表示されました（node_modules は除外）。",
            ),
            (
                "STEP 4 / 7：置換前プレビューで差分を確認",
                "書き換える前に「置換前プレビュー」で変更箇所を確認できます。\n\n"
                "「次へ」を押すと差分プレビュー画面が開きます。\n"
                "赤（削除/置換前）と緑（追加/置換後）の表示を確認して閉じてください。",
                "置換前プレビュー画面で変更前後の差分を確認しました。",
            ),
            (
                "STEP 5 / 7：バックアップ作成と一括置換の実行",
                "「次へ」を押すと、元ファイルをバックアップフォルダへ保存したうえで\n"
                "一括置換を実行します。一覧の「状態」が「置換済」に変わります。",
                "バックアップを保存し、一括置換を実行しました（一覧が「置換済」に更新）。",
            ),
            (
                "STEP 6 / 7：バックアップからの復元を体験",
                "間違えて置換してしまった場合でも、バックアップから元の状態へ戻せます。\n\n"
                "「次へ」を押すと専用の復元ダイアログが開きます。\n"
                "「選択ファイルを復元」を押して、元に戻す操作を体験してください。",
                "バックアップ復元ダイアログで元ファイルを復元しました。",
            ),
            (
                "STEP 7 / 7：レクチャーモードの終了",
                "検索 → プリセット → プレビュー → 一括置換 → バックアップ復元の\n"
                "すべてのステップを体験できました。\n\n"
                "下の「レクチャーモードを終了する」ボタンを押すと、\n"
                "レクチャー用の入力欄・一覧・一時フォルダ・練習用プリセットを片付けて終了します。",
                "レクチャー完了です。「レクチャーモードを終了する」を押して終了してください。",
            ),
        ]

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=20, pady=16)
        frame.pack(fill=tk.BOTH, expand=True)

        lbl_step_title = tk.Label(
            frame,
            text=steps[0][0],
            anchor="w",
            bg=self.BG_CARD,
            fg=self.ACCENT_BLUE,
            font=("Meiryo UI", 10, "bold"),
        )
        lbl_step_title.pack(fill=tk.X, pady=(0, 8))

        lbl_step_body = tk.Label(
            frame,
            text=steps[0][1],
            justify=tk.LEFT,
            anchor="nw",
            wraplength=540,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9),
            padx=12,
            pady=10,
        )
        lbl_step_body.pack(fill=tk.BOTH, expand=True, pady=(0, 12))

        btn_row = tk.Frame(frame, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X)

        def finish_and_cleanup_demo():
            self.demo_completed_once = True
            self._set_setting("demo_completed_once", "1")
            self._clear_demo_screen_state(demo_preset_name=demo_preset_name)
            self._save_all_ui_state_now()
            dlg.destroy()

        def run_step_action():
            idx = step_idx["cur"]
            if idx == 0:
                self.dir_var.set(sample_dir)
                self.sub_var.set(True)
                self.filter_var.set("*.html")
                self.exclude_var.set("node_modules;.git")
                self._replace_text_widget_content(self.before_text, search_sample)
                self._replace_text_widget_content(self.after_text, replace_sample)
                self._show_demo_banner(steps[0][0], steps[0][2], finish_and_cleanup_demo)
                self.status_msg_var.set("レクチャーSTEP 1: 練習用条件を入力しました")
            elif idx == 1:
                self._save_preset_to_db(demo_preset_name, search_sample, replace_sample)
                self.before_text.delete("1.0", tk.END)
                self.after_text.delete("1.0", tk.END)
                presets = {p["name"]: p for p in self._get_presets()}
                if demo_preset_name in presets:
                    self._apply_preset_record(presets[demo_preset_name])
                self._show_demo_banner(steps[1][0], steps[1][2], finish_and_cleanup_demo)
                self.status_msg_var.set(
                    f"レクチャーSTEP 2: プリセット「{demo_preset_name}」を保存・読込しました"
                )
            elif idx == 2:
                self.clear_file_list()
                self._append_tree_row(
                    "index.html",
                    sample_dir,
                    os.path.join(sample_dir, "index.html"),
                    1,
                    "utf-8",
                    "LF",
                )
                self._append_tree_row(
                    "about.html",
                    os.path.join(sample_dir, "pages"),
                    os.path.join(sample_dir, "pages", "about.html"),
                    2,
                    "utf-8",
                    "LF",
                )
                self._show_demo_banner(steps[2][0], steps[2][2], finish_and_cleanup_demo)
                self.status_msg_var.set("レクチャーSTEP 3: 2ファイル（合計3箇所）を抽出しました")
            elif idx == 3:
                self.open_replace_preview_dialog(proceed_to_replace=False)
                self._show_demo_banner(steps[3][0], steps[3][2], finish_and_cleanup_demo)
                self.status_msg_var.set("レクチャーSTEP 4: 置換前プレビューを確認しました")
            elif idx == 4:
                run_name = f"{_BACKUP_FOLDER_PREFIX}demo_step"
                backed_records: list[dict] = []
                for iid, info in self.item_data.items():
                    fp = info["full_path"]
                    try:
                        with open(fp, "r", encoding="utf-8", newline="") as rf:
                            txt = rf.read()
                        cnt = txt.count(search_sample)
                        if cnt > 0 and self._demo_backup_dir:
                            rel_p = self._compute_backup_relative_path(fp, base_root=sample_dir)
                            saved_root = self._create_backup_if_enabled(
                                fp,
                                run_name,
                                base_root=sample_dir,
                                backup_root_override=self._demo_backup_dir,
                            )
                            if saved_root:
                                backed_records.append(
                                    {"rel_path": rel_p, "full_path": fp, "count": cnt}
                                )
                        with open(fp, "w", encoding="utf-8", newline="") as wf:
                            wf.write(txt.replace(search_sample, replace_sample))
                        vals = list(self.tree.item(iid, "values"))
                        vals[0] = "置換済"
                        self.tree.item(iid, values=vals)
                    except OSError:
                        pass
                if self._demo_backup_dir:
                    created_gen_dir = os.path.join(self._demo_backup_dir, run_name)
                    self._demo_created_backup_dirs.append(created_gen_dir)
                if backed_records and self._demo_backup_dir:
                    self._write_backup_metadata(
                        run_folder_name=run_name,
                        search_root=sample_dir,
                        search_str=search_sample,
                        replace_str=replace_sample,
                        backed_up_records=backed_records,
                        stopped=False,
                        memo="レクチャーモード練習バックアップ",
                        backup_root_override=self._demo_backup_dir,
                        filter_text="*.html",
                        exclude_text="node_modules;.git",
                        encoding_text="自動判別",
                        newline_text="変更しない",
                        date_summary=self._get_date_mode_summary(),
                    )
                self._show_demo_banner(steps[4][0], steps[4][2], finish_and_cleanup_demo)
                self.status_msg_var.set("レクチャーSTEP 5: バックアップ保存＆一括置換を実行しました")
            elif idx == 5:
                self._open_demo_backup_restore_dialog(
                    demo_bk_dir,
                    dlg,
                    sample_dir=sample_dir,
                    search_sample=search_sample,
                    replace_sample=replace_sample,
                )
                self._show_demo_banner(steps[5][0], steps[5][2], finish_and_cleanup_demo)
                self.status_msg_var.set("レクチャーSTEP 6: バックアップ復元を体験しました")
            elif idx == 6:
                self.demo_completed_once = True
                self._set_setting("demo_completed_once", "1")
                finish_and_cleanup_demo()
                return

            if idx + 1 < len(steps):
                step_idx["cur"] = idx + 1
                t_next, b_next, _ = steps[step_idx["cur"]]
                lbl_step_title.config(text=t_next)
                lbl_step_body.config(text=b_next)
                _sync_step_buttons(step_idx["cur"])
            else:
                finish_and_cleanup_demo()

        btn_exit_only = RoundedButton(
            btn_row,
            text="レクチャーモードを終了する",
            command=finish_and_cleanup_demo,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=196,
            height=30,
            radius=8,
            font=("Meiryo UI", 9, "bold"),
        )

        btn_exit_sub = RoundedButton(
            btn_row,
            text="終了する",
            command=finish_and_cleanup_demo,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=102,
            height=30,
            radius=8,
        )

        btn_next = RoundedButton(
            btn_row,
            text="次へ",
            command=run_step_action,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=166,
            height=30,
            radius=8,
            font=("Meiryo UI", 9, "bold"),
        )

        def _sync_step_buttons(cur_idx: int):
            btn_exit_only.pack_forget()
            btn_exit_sub.pack_forget()
            btn_next.pack_forget()
            if cur_idx >= len(steps) - 1:
                btn_exit_only.pack(side=tk.RIGHT)
            else:
                btn_exit_sub.pack(side=tk.RIGHT)
                btn_next.pack(side=tk.RIGHT, padx=(0, 8))

        _sync_step_buttons(0)

        dlg.protocol("WM_DELETE_WINDOW", finish_and_cleanup_demo)
        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")

    def _build_ui(self):
        status_frame = tk.Frame(self.root, bg=self.BG_APP, height=24)
        status_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=12, pady=(0, 6))

        self.status_count_var = tk.StringVar(value="抽出ファイル数: 0")
        lbl_count = tk.Label(
            status_frame,
            textvariable=self.status_count_var,
            anchor="w",
            font=("Meiryo UI", 9, "bold"),
            fg=self.ACCENT_BLUE,
            bg=self.BG_APP,
            padx=4,
        )
        lbl_count.pack(side=tk.LEFT)

        self.status_msg_var = tk.StringVar(value="")
        lbl_msg = tk.Label(
            status_frame,
            textvariable=self.status_msg_var,
            anchor="w",
            font=("Meiryo UI", 9),
            fg=self.TEXT_SUB,
            bg=self.BG_APP,
        )
        lbl_msg.pack(side=tk.LEFT, padx=(10, 0), fill=tk.X, expand=True)

        main_frame = tk.Frame(self.root, bg=self.BG_APP)
        main_frame.pack(side=tk.TOP, fill=tk.BOTH, expand=True, padx=12, pady=(8, 4))

        self._build_left_sidebar(main_frame)
        self._build_right_panes(main_frame)

    def _add_step_header(
        self, parent: tk.Widget, step_num: str, title: str, top_pad: int = 8, help_topic: str | None = None
    ):
        row = tk.Frame(parent, bg=self.BG_CARD)
        row.pack(fill=tk.X, padx=12, pady=(top_pad, 5))

        badge = tk.Canvas(
            row, width=20, height=20, bg=self.BG_CARD, highlightthickness=0, bd=0
        )
        badge.pack(side=tk.LEFT, padx=(0, 7))
        draw_smooth_rounded_box(
            badge,
            width=20,
            height=20,
            radius=6,
            bg_outer=self.BG_CARD,
            bg_inner=self.BG_BADGE,
            border_color=self.BG_BADGE,
            border_width=0,
        )
        badge.create_text(
            10, 10, text=step_num, fill=self.ACCENT_BLUE, font=("Meiryo UI", 8, "bold")
        )

        tk.Label(
            row,
            text=title,
            anchor="w",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.LEFT, fill=tk.X, expand=True)

        if help_topic:
            self._create_big_help_badge(row, help_topic, bg_outer=self.BG_CARD)

    def _add_card_divider(self, parent: tk.Widget):
        tk.Frame(parent, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, padx=12, pady=(5, 4))

    def _build_left_sidebar(self, parent: tk.Widget):
        sidebar_card = RoundedCard(
            parent,
            bg_outer=self.BG_APP,
            bg_card=self.BG_CARD,
            border_color=self.BORDER_SOFT,
            radius=12,
            width=272,
        )
        sidebar_card.pack(side=tk.LEFT, fill=tk.Y, padx=(0, 10))
        sidebar_card.pack_propagate(False)
        left_body = sidebar_card.inner

        font_norm = ("Meiryo UI", 9)

        self._add_step_header(left_body, "1", "検索対象と条件", top_pad=8, help_topic="folder")

        dir_label_frame = tk.Frame(left_body, bg=self.BG_CARD)
        dir_label_frame.pack(fill=tk.X, padx=14, pady=(1, 1))
        tk.Label(
            dir_label_frame, text="対象フォルダ", bg=self.BG_CARD, fg=self.TEXT_SUB, font=("Meiryo UI", 8)
        ).pack(side=tk.LEFT)
        lbl_ref = tk.Label(
            dir_label_frame,
            text="参照...",
            fg=self.ACCENT_BLUE,
            bg=self.BG_CARD,
            cursor="hand2",
            font=("Meiryo UI", 8, "bold"),
        )
        lbl_ref.pack(side=tk.RIGHT)
        lbl_ref.bind("<Button-1>", lambda e: self.select_folder())

        self.dir_var = tk.StringVar()
        self.dir_field = ModernComboInput(
            left_body,
            variable=self.dir_var,
            on_change=self._schedule_save_layout,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=28,
            font=font_norm,
        )
        self.dir_field.pack(fill=tk.X, padx=12, pady=(0, 4))

        self.sub_var = tk.BooleanVar(value=True)
        ModernCheckbutton(
            left_body,
            text="サブフォルダも対象にする",
            variable=self.sub_var,
            bg_outer=self.BG_CARD,
            command=self._schedule_save_layout,
            font=font_norm,
        ).pack(fill=tk.X, padx=12, pady=(0, 4))

        filter_lbl_row = tk.Frame(left_body, bg=self.BG_CARD)
        filter_lbl_row.pack(fill=tk.X, padx=14, pady=(0, 1))
        tk.Label(
            filter_lbl_row, text="ファイル名フィルタ（拡張子）", anchor="w", bg=self.BG_CARD, fg=self.TEXT_SUB, font=("Meiryo UI", 8)
        ).pack(side=tk.LEFT)
        self._create_big_help_badge(filter_lbl_row, "extension", bg_outer=self.BG_CARD)

        self.filter_var = tk.StringVar(value=self.DEFAULT_FILTER)
        self.filter_field = ModernComboInput(
            left_body,
            variable=self.filter_var,
            values=self.WEB_FILTER_PRESETS,
            on_change=self._schedule_save_layout,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=28,
            font=font_norm,
        )
        self.filter_field.pack(fill=tk.X, padx=12, pady=(0, 4))

        ex_lbl_row = tk.Frame(left_body, bg=self.BG_CARD)
        ex_lbl_row.pack(fill=tk.X, padx=14, pady=(0, 1))
        tk.Label(
            ex_lbl_row, text="除外フォルダ・パターン", anchor="w", bg=self.BG_CARD, fg=self.TEXT_SUB, font=("Meiryo UI", 8)
        ).pack(side=tk.LEFT)
        self._create_big_help_badge(ex_lbl_row, "exclude", bg_outer=self.BG_CARD)

        self.exclude_var = tk.StringVar(value=self.DEFAULT_EXCLUDE)
        self.exclude_field = ModernComboInput(
            left_body,
            variable=self.exclude_var,
            values=self.EXCLUDE_PRESETS,
            on_change=self._schedule_save_layout,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=28,
            font=font_norm,
        )
        self.exclude_field.pack(fill=tk.X, padx=12, pady=(0, 4))

        enc_lbl_row = tk.Frame(left_body, bg=self.BG_CARD)
        enc_lbl_row.pack(fill=tk.X, padx=14, pady=(0, 1))
        tk.Label(
            enc_lbl_row, text="読み込み文字コード", anchor="w", bg=self.BG_CARD, fg=self.TEXT_SUB, font=("Meiryo UI", 8)
        ).pack(side=tk.LEFT)
        self._create_big_help_badge(enc_lbl_row, "encoding", bg_outer=self.BG_CARD)

        self.encoding_var = tk.StringVar(value=self.DEFAULT_ENCODING)
        self.enc_field = ModernSelectBox(
            left_body,
            variable=self.encoding_var,
            values=self.ENCODING_OPTIONS,
            on_change=self._schedule_save_layout,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=28,
            font=font_norm,
        )
        self.enc_field.pack(fill=tk.X, padx=12, pady=(0, 4))

        lbl_set_before = tk.Label(
            left_body,
            text="検索テキスト読込 / プリセット ▾",
            fg=self.ACCENT_BLUE,
            bg=self.BG_CARD,
            cursor="hand2",
            anchor="w",
            font=("Meiryo UI", 8),
        )
        lbl_set_before.pack(fill=tk.X, padx=14, pady=(2, 2))
        lbl_set_before.bind("<Button-1>", lambda e: self.show_text_helper_menu(e, is_before=True))

        self._add_card_divider(left_body)

        self._add_step_header(left_body, "2", "対象ファイルの抽出", top_pad=2)

        btn_search_frame = tk.Frame(left_body, bg=self.BG_CARD)
        btn_search_frame.pack(fill=tk.X, padx=12, pady=(2, 3))
        self.btn_search = RoundedButton(
            btn_search_frame,
            text="検索実行",
            command=self.start_search,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=146,
            height=29,
            radius=8,
            font=("Meiryo UI", 9, "bold"),
        )
        self.btn_search.pack(side=tk.LEFT, padx=(0, 6))

        self.btn_search_stop = RoundedButton(
            btn_search_frame,
            text="中断",
            command=self.request_stop,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=76,
            height=29,
            radius=8,
        )
        self.btn_search_stop.set_state(tk.DISABLED)
        self.btn_search_stop.pack(side=tk.LEFT)

        self._add_card_divider(left_body)

        self._add_step_header(left_body, "3", "出力・改行・日付保持", top_pad=2, help_topic="backup")

        nl_lbl_row = tk.Frame(left_body, bg=self.BG_CARD)
        nl_lbl_row.pack(fill=tk.X, padx=14, pady=(0, 1))
        tk.Label(
            nl_lbl_row, text="保存時の改行コード", anchor="w", bg=self.BG_CARD, fg=self.TEXT_SUB, font=("Meiryo UI", 8)
        ).pack(side=tk.LEFT)
        self._create_big_help_badge(nl_lbl_row, "newline", bg_outer=self.BG_CARD)

        self.newline_var = tk.StringVar(value=self.DEFAULT_NEWLINE)
        self.nl_field = ModernSelectBox(
            left_body,
            variable=self.newline_var,
            values=self.NEWLINE_OPTIONS,
            on_change=self._schedule_save_layout,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=28,
            font=font_norm,
        )
        self.nl_field.pack(fill=tk.X, padx=12, pady=(0, 4))

        dates_row = tk.Frame(left_body, bg=self.BG_CARD)
        dates_row.pack(fill=tk.X, padx=12, pady=(0, 2))
        ModernCheckbutton(
            dates_row,
            text="ファイルの日付を保持する",
            variable=self.preserve_dates_var,
            bg_outer=self.BG_CARD,
            command=self._on_toggle_preserve_dates_sidebar,
            font=font_norm,
        ).pack(side=tk.LEFT)
        self._create_big_help_badge(dates_row, "dates", bg_outer=self.BG_CARD)

        lbl_set_after = tk.Label(
            left_body,
            text="置換後テキスト読込 / プリセット ▾",
            fg=self.ACCENT_BLUE,
            bg=self.BG_CARD,
            cursor="hand2",
            anchor="w",
            font=("Meiryo UI", 8),
        )
        lbl_set_after.pack(fill=tk.X, padx=14, pady=(2, 2))
        lbl_set_after.bind("<Button-1>", lambda e: self.show_text_helper_menu(e, is_before=False))

        self._add_card_divider(left_body)

        self._add_step_header(left_body, "4", "一括置換の実行", top_pad=2)

        btn_replace_frame = tk.Frame(left_body, bg=self.BG_CARD)
        btn_replace_frame.pack(fill=tk.X, padx=12, pady=(2, 4))
        self.btn_replace = RoundedButton(
            btn_replace_frame,
            text="置換実行",
            command=self.start_replace,
            bg_outer=self.BG_CARD,
            variant="success",
            width=146,
            height=29,
            radius=8,
            font=("Meiryo UI", 9, "bold"),
        )
        self.btn_replace.pack(side=tk.LEFT, padx=(0, 6))

        self.btn_replace_stop = RoundedButton(
            btn_replace_frame,
            text="中断",
            command=self.request_stop,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=76,
            height=29,
            radius=8,
        )
        self.btn_replace_stop.set_state(tk.DISABLED)
        self.btn_replace_stop.pack(side=tk.LEFT)

        self.progress = ttk.Progressbar(
            left_body,
            mode="indeterminate",
            maximum=100,
            style="Modern.Horizontal.TProgressbar",
        )
        self.progress["value"] = 0

        self._build_pulse_loader(left_body)

    def _build_pulse_loader(self, parent: tk.Widget):
        self.loader_canvas = tk.Canvas(
            parent,
            width=120,
            height=28,
            bg=self.BG_CARD,
            highlightthickness=0,
        )
        self.loader_canvas.pack(pady=(2, 4))
        self._draw_pulse_frame(active=False)

    def _draw_pulse_frame(self, active: bool):
        c = self.loader_canvas
        c.delete("all")
        cy = 14.0
        centers_x = [40.0, 60.0, 80.0]

        for idx, cx in enumerate(centers_x):
            if not active:
                r = 3.5
                color = "#e2e8f0"
                y_offset = 0.0
            else:
                wave = math.sin(self.anim_phase - idx * 1.15)
                norm = (wave + 1.0) / 2.0
                r = 3.5 + norm * 2.5
                y_offset = -wave * 3.5
                if norm > 0.66:
                    color = "#2563eb"
                elif norm > 0.33:
                    color = "#60a5fa"
                else:
                    color = "#bfdbfe"

            c.create_oval(
                cx - r,
                cy + y_offset - r,
                cx + r,
                cy + y_offset + r,
                fill=color,
                outline="",
                width=0,
            )

    def _start_loader(self):
        if self.is_loading_anim:
            return
        self.is_loading_anim = True
        self._animate_loader()

    def _animate_loader(self):
        if not self.is_loading_anim:
            return
        self._draw_pulse_frame(active=True)
        self.anim_phase += 0.35
        self.anim_after_id = self._safe_ui_after(45, self._animate_loader)

    def _stop_loader(self):
        self.is_loading_anim = False
        if self.anim_after_id is not None:
            try:
                self.root.after_cancel(self.anim_after_id)
            except tk.TclError:
                pass
            self.anim_after_id = None
        self._draw_pulse_frame(active=False)

    def _build_right_panes(self, parent: tk.Widget):
        self.right_paned = tk.PanedWindow(
            parent, orient=tk.VERTICAL, sashwidth=8, sashrelief=tk.FLAT, bg=self.BG_APP
        )
        self.right_paned.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self.right_paned.bind("<ButtonRelease-1>", lambda e: self._schedule_save_layout())

        top_card = RoundedCard(
            self.right_paned,
            bg_outer=self.BG_APP,
            bg_card=self.BG_CARD,
            border_color=self.BORDER_SOFT,
            radius=12,
        )
        self.right_paned.add(top_card, height=int(self.DEFAULT_RIGHT_PANED_SASH))
        top_body = top_card.inner

        top_bar = tk.Frame(top_body, bg=self.BG_CARD, height=34)
        top_bar.pack(fill=tk.X, padx=12, pady=(8, 4))
        tk.Label(
            top_bar,
            text="置換テキストの編集",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 10, "bold"),
        ).pack(side=tk.LEFT)

        RoundedButton(
            top_bar,
            text="プリセット...",
            command=self.open_preset_dialog,
            bg_outer=self.BG_CARD,
            variant="subtle",
            width=82,
            height=24,
            radius=6,
            font=("Meiryo UI", 8),
        ).pack(side=tk.LEFT, padx=(8, 4))

        RoundedButton(
            top_bar,
            text="⇅ 入替",
            command=self.swap_search_replace_texts,
            bg_outer=self.BG_CARD,
            variant="subtle",
            width=66,
            height=24,
            radius=6,
            font=("Meiryo UI", 8),
        ).pack(side=tk.LEFT)

        self.btn_redo = RoundedButton(
            top_bar,
            text="やり直し",
            command=self.edit_redo,
            bg_outer=self.BG_CARD,
            variant="subtle",
            width=68,
            height=24,
            radius=6,
            font=("Meiryo UI", 8),
        )
        self.btn_redo.pack(side=tk.RIGHT, padx=(4, 0))
        self.btn_redo.set_state(tk.DISABLED)

        self.btn_undo = RoundedButton(
            top_bar,
            text="元に戻す",
            command=self.edit_undo,
            bg_outer=self.BG_CARD,
            variant="subtle",
            width=68,
            height=24,
            radius=6,
            font=("Meiryo UI", 8),
        )
        self.btn_undo.pack(side=tk.RIGHT, padx=4)
        self.btn_undo.set_state(tk.DISABLED)

        self.text_paned = tk.PanedWindow(
            top_body, orient=tk.HORIZONTAL, sashwidth=8, sashrelief=tk.FLAT, bg=self.BG_CARD
        )
        self.text_paned.pack(fill=tk.BOTH, expand=True, padx=12, pady=(2, 10))
        self.text_paned.bind("<Configure>", lambda _e: self._apply_auto_sizer("equal"))
        self.text_paned.bind("<ButtonRelease-1>", lambda _e: self._schedule_save_layout())

        before_wrap = tk.Frame(self.text_paned, bg=self.BG_CARD)
        self.text_paned.add(before_wrap, minsize=120)
        tk.Label(
            before_wrap,
            text="検索するテキスト",
            anchor="w",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=("Meiryo UI", 8, "bold"),
        ).pack(fill=tk.X, padx=2, pady=(0, 3))

        before_field = RoundedField(
            before_wrap,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            radius=9,
            height=None,
            pad_x=2,
            pad_y=2,
        )
        before_field.pack(fill=tk.BOTH, expand=True)
        self.before_text, self.before_vsb, self.before_hsb = self._create_scrolled_text(
            before_field.inner, self.BG_SURFACE
        )
        self.before_text.bind("<<Modified>>", self._on_before_text_modified)
        self.before_text.bind("<FocusIn>", lambda e: self._on_editor_focus_in("before", before_field))
        self.before_text.bind("<FocusOut>", lambda e: before_field.set_focus(False))

        after_wrap = tk.Frame(self.text_paned, bg=self.BG_CARD)
        self.text_paned.add(after_wrap, minsize=120)
        tk.Label(
            after_wrap,
            text="置き換えるテキスト",
            anchor="w",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=("Meiryo UI", 8, "bold"),
        ).pack(fill=tk.X, padx=2, pady=(0, 3))

        after_field = RoundedField(
            after_wrap,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            radius=9,
            height=None,
            pad_x=2,
            pad_y=2,
        )
        after_field.pack(fill=tk.BOTH, expand=True)
        self.after_text, self.after_vsb, self.after_hsb = self._create_scrolled_text(
            after_field.inner, self.BG_SURFACE
        )
        self.after_text.bind("<<Modified>>", self._on_after_text_modified)
        self.after_text.bind("<FocusIn>", lambda e: self._on_editor_focus_in("after", after_field))
        self.after_text.bind("<FocusOut>", lambda e: after_field.set_focus(False))

        self.before_text.configure(
            yscrollcommand=lambda f, l: self._sync_yview_from(
                self.before_text, self.after_text, self.before_vsb, f, l
            ),
            xscrollcommand=lambda f, l: self._sync_xview_from(
                self.before_text, self.after_text, self.before_hsb, f, l
            ),
        )
        self.after_text.configure(
            yscrollcommand=lambda f, l: self._sync_yview_from(
                self.after_text, self.before_text, self.after_vsb, f, l
            ),
            xscrollcommand=lambda f, l: self._sync_xview_from(
                self.after_text, self.before_text, self.after_hsb, f, l
            ),
        )

        bottom_card = RoundedCard(
            self.right_paned,
            bg_outer=self.BG_APP,
            bg_card=self.BG_CARD,
            border_color=self.BORDER_SOFT,
            radius=10,
            padding=1,
        )
        self.right_paned.add(bottom_card)
        bottom_body = bottom_card.inner

        self.tree_title_var = tk.StringVar(value="抽出ファイル一覧")
        bottom_bar = tk.Frame(bottom_body, bg=self.BG_CARD, height=34)
        bottom_bar.pack(fill=tk.X, padx=8, pady=(6, 4))
        tk.Label(
            bottom_bar,
            textvariable=self.tree_title_var,
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 10, "bold"),
        ).pack(side=tk.LEFT)

        RoundedButton(
            bottom_bar,
            text="表示項目の調整...",
            command=self.open_column_settings_dialog,
            bg_outer=self.BG_CARD,
            variant="subtle",
            width=116,
            height=26,
            radius=7,
            font=("Meiryo UI", 8),
        ).pack(side=tk.RIGHT)

        self.tree_frame = tk.Frame(bottom_body, bg=self.BG_CARD)
        self.tree_frame.pack(fill=tk.BOTH, expand=True, padx=6, pady=(6, 6))

        col_ids = [col[0] for col in self.ALL_COLUMNS]
        self.tree = ttk.Treeview(
            self.tree_frame,
            columns=col_ids,
            show="tree headings",
            selectmode="extended",
            style="Modern.Treeview",
        )

        self.tree.tag_configure("evenrow", background="#ffffff")
        self.tree.tag_configure("oddrow", background="#f8fafc")

        self.tree.heading("#0", text="対象")
        self.tree.column(
            "#0", width=self.DEFAULT_COL_WIDTH_CHECK, minwidth=36, anchor="center", stretch=False
        )

        for col_id, col_title, col_width, col_anchor in self.ALL_COLUMNS:
            self.tree.heading(col_id, text=col_title)
            self.tree.column(col_id, width=col_width, minwidth=36, anchor=col_anchor, stretch=True)

        self.tree_vsb = ModernScrollbar(
            self.tree_frame,
            orient=tk.VERTICAL,
            command=self.tree.yview,
            bg_track=self.BG_CARD,
            thickness=9,
            always_show=False,
        )
        self.tree_hsb = ModernScrollbar(
            self.tree_frame,
            orient=tk.HORIZONTAL,
            command=self._on_tree_xscroll,
            bg_track=self.BG_CARD,
            thickness=9,
            always_show=False,
        )
        self.tree.configure(yscrollcommand=self.tree_vsb.set, xscrollcommand=self.tree_hsb.set)

        self.tree.grid(row=0, column=0, sticky="nsew")
        self.tree_vsb.grid(row=0, column=1, sticky="ns")
        self.tree_hsb.grid(row=1, column=0, sticky="ew")
        self.tree_vsb.grid_remove()
        self.tree_hsb.grid_remove()
        self.tree_frame.grid_rowconfigure(0, weight=1)
        self.tree_frame.grid_columnconfigure(0, weight=1)

        self.tree.bind("<Button-1>", self._on_tree_click)
        self.tree.bind("<space>", self._on_tree_space)
        self.tree.bind("<Delete>", self._on_tree_delete_key)
        self.tree.bind("<Control-a>", self._on_tree_select_all_key)
        self.tree.bind("<Control-A>", self._on_tree_select_all_key)
        self.tree.bind("<Control-i>", self._on_tree_invert_selection_key)
        self.tree.bind("<Control-I>", self._on_tree_invert_selection_key)
        self.tree.bind("<Control-Shift-A>", self._on_tree_check_all_key)
        self.tree.bind("<Control-Shift-I>", self._on_tree_invert_checked_key)
        self.tree.bind("<Double-1>", self._on_tree_double_click)
        self.tree.bind("<Button-3>", self._on_tree_right_click)
        self.tree.bind("<Configure>", self._on_tree_geometry_changed)
        self.tree.bind("<B1-Motion>", lambda e: self._safe_ui_after(0, self._update_column_dividers))
        self.tree.bind("<ButtonRelease-1>", self._on_tree_button_release)

    def _on_editor_focus_in(self, mode: str, field: RoundedField):
        field.set_focus(True)
        self._last_editable_widget = self.before_text if mode == "before" else self.after_text
        self._apply_auto_sizer(mode)
        self._refresh_undo_redo_buttons()

    def _on_before_text_modified(self, _event):
        if getattr(self, "_in_before_mod", False):
            return
        self._in_before_mod = True
        try:
            if self.before_text.edit_modified():
                self.before_text.edit_modified(False)
                self._schedule_save_texts()
                self._refresh_undo_redo_buttons()
                self._schedule_text_decorations("before", self.before_text)
        except tk.TclError:
            pass
        finally:
            self._in_before_mod = False

    def _on_after_text_modified(self, _event):
        if getattr(self, "_in_after_mod", False):
            return
        self._in_after_mod = True
        try:
            if self.after_text.edit_modified():
                self.after_text.edit_modified(False)
                self._schedule_save_texts()
                self._refresh_undo_redo_buttons()
                self._schedule_text_decorations("after", self.after_text)
        except tk.TclError:
            pass
        finally:
            self._in_after_mod = False

    def _refresh_undo_redo_buttons(self):
        if not hasattr(self, "btn_undo") or not hasattr(self, "btn_redo"):
            return
        w = self._get_active_editable_widget()
        target = w if isinstance(w, tk.Text) else self.before_text

        can_undo = False
        try:
            can_undo = bool(int(target.tk.call(target._w, "edit", "canundo")))
        except tk.TclError:
            can_undo = False

        can_redo = False
        try:
            can_redo = bool(int(target.tk.call(target._w, "edit", "canredo")))
        except tk.TclError:
            can_redo = False

        self.btn_undo.set_state(tk.NORMAL if can_undo else tk.DISABLED)
        self.btn_redo.set_state(tk.NORMAL if can_redo else tk.DISABLED)

    def _on_tree_geometry_changed(self, event):
        last_w = getattr(self, "_last_tree_width", None)
        if last_w is None or abs(event.width - last_w) >= 4:
            self._last_tree_width = event.width
            self._auto_fit_column_widths()
        self._safe_ui_after(0, self._update_column_dividers)
        self._schedule_save_layout()

    def _on_tree_button_release(self, _event):
        self._safe_ui_after(0, self._update_column_dividers)
        self._schedule_save_layout()

    def _create_scrolled_text(
        self, parent: tk.Widget, bg_color: str
    ) -> tuple[tk.Text, ModernScrollbar, ModernScrollbar]:
        container = tk.Frame(parent, bg=bg_color)
        container.pack(fill=tk.BOTH, expand=True)

        txt = tk.Text(
            container,
            wrap=tk.NONE,
            undo=True,
            font=("Meiryo UI", self.editor_font_size),
            bg=bg_color,
            fg=self.TEXT_MAIN,
            insertbackground=self.ACCENT_BLUE,
            selectbackground="#bfdbfe",
            selectforeground=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
            padx=4,
            pady=2,
        )
        self._configure_text_graphical_tags(txt)

        vsb = ModernScrollbar(
            container,
            orient=tk.VERTICAL,
            command=txt.yview,
            bg_track=bg_color,
            thickness=10,
            always_show=True,
        )
        hsb = ModernScrollbar(
            container,
            orient=tk.HORIZONTAL,
            command=txt.xview,
            bg_track=bg_color,
            thickness=10,
            always_show=True,
        )
        txt.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)

        txt.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")
        hsb.grid(row=1, column=0, sticky="ew")
        container.grid_rowconfigure(0, weight=1)
        container.grid_columnconfigure(0, weight=1)
        return txt, vsb, hsb

    def _apply_visible_columns(self, auto_fit: bool = True):
        self.tree["displaycolumns"] = self.visible_columns
        if auto_fit:
            self._auto_fit_column_widths()
        else:
            self._apply_saved_column_widths()
        self._safe_ui_after(0, self._update_column_dividers)

    def reset_column_widths(self):
        self._auto_fit_column_widths()
        for cid, w_val in self.saved_col_widths.items():
            self._set_setting(f"col_width_{cid}", str(w_val))
        self._safe_ui_after(0, self._update_column_dividers)

    def _on_tree_xscroll(self, *args):
        self.tree.xview(*args)
        self._safe_ui_after(0, self._update_column_dividers)

    def _update_column_dividers(self):
        for div in self.col_dividers:
            try:
                div.destroy()
            except tk.TclError:
                pass
        self.col_dividers.clear()

        tree_w = self.tree.winfo_width()
        tree_h = self.tree.winfo_height()
        if tree_w <= 10 or tree_h <= 10:
            return

        active_cols = ["#0"] + list(self.tree["displaycolumns"])
        col_widths = [int(self.tree.column(c, "width")) for c in active_cols]
        total_col_w = sum(col_widths)
        x_start_frac, _ = self.tree.xview()
        scroll_offset = int(round(x_start_frac * total_col_w))

        cum_x = -scroll_offset
        for w in col_widths:
            cum_x += w
            if 1 <= cum_x < tree_w - 1:
                line = tk.Frame(self.tree, width=1, bg=self.DIVIDER_COLOR)
                line.place(x=cum_x, y=0, height=tree_h)
                self.col_dividers.append(line)

    def open_column_settings_dialog(self):
        dlg = tk.Toplevel(self.root)
        dlg.title("表示項目の調整")
        dlg.geometry("350x330")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=20, pady=16)
        frame.pack(fill=tk.BOTH, expand=True)

        tk.Label(
            frame,
            text="一覧に表示する項目（選択数に応じて列幅を自動調整）",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 8))

        col_vars: dict[str, tk.BooleanVar] = {}
        for col_id, col_title, _, _ in self.ALL_COLUMNS:
            var = tk.BooleanVar(value=(col_id in self.visible_columns))
            col_vars[col_id] = var
            ModernCheckbutton(
                frame,
                text=col_title,
                variable=var,
                bg_outer=self.BG_CARD,
                font=("Meiryo UI", 9),
            ).pack(fill=tk.X, pady=2)

        def reset_default():
            for cid, var in col_vars.items():
                var.set(cid in self.DEFAULT_VISIBLE_COLS)

        def apply_and_close():
            selected = [cid for cid, _, _, _ in self.ALL_COLUMNS if col_vars[cid].get()]
            if not selected:
                ModernDialog.show_warning(
                    dlg, "確認", "少なくとも1つの項目を表示対象に選択してください。"
                )
                return
            self.visible_columns = selected
            self._apply_visible_columns(auto_fit=True)
            self._set_setting("visible_columns", ",".join(selected))
            for cid, w_val in self.saved_col_widths.items():
                self._set_setting(f"col_width_{cid}", str(w_val))
            dlg.destroy()

        btn_row = tk.Frame(frame, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X, pady=(14, 0))

        RoundedButton(
            btn_row,
            text="初期値に戻す",
            command=reset_default,
            bg_outer=self.BG_CARD,
            variant="subtle",
            width=96,
            height=28,
            radius=7,
            font=("Meiryo UI", 8),
        ).pack(side=tk.LEFT)

        RoundedButton(
            btn_row,
            text="キャンセル",
            command=dlg.destroy,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=82,
            height=28,
            radius=7,
        ).pack(side=tk.RIGHT, padx=(6, 0))

        RoundedButton(
            btn_row,
            text="OK",
            command=apply_and_close,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=76,
            height=28,
            radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT)

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")

    def _refresh_row_stripes(self):
        for idx, item_id in enumerate(self.tree.get_children()):
            tag = "evenrow" if idx % 2 == 0 else "oddrow"
            self.tree.item(item_id, tags=(tag,))

    def swap_search_replace_texts(self):
        b_val = self.before_text.get("1.0", "end-1c")
        a_val = self.after_text.get("1.0", "end-1c")
        if not b_val and not a_val:
            return
        self.before_text.delete("1.0", tk.END)
        self.before_text.insert("1.0", a_val)
        self.after_text.delete("1.0", tk.END)
        self.after_text.insert("1.0", b_val)
        self._schedule_save_texts()
        self._refresh_undo_redo_buttons()
        self._apply_text_decorations_all()
        self.status_msg_var.set("検索テキストと置換後テキストを入れ替えました")

    def _on_any_key_for_paren(self, event):
        widget = event.widget
        ch = getattr(event, "char", "")
        if ch not in ("(", ")"):
            return None
        try:
            if isinstance(widget, tk.Text) and str(widget.cget("state")) == tk.NORMAL:
                if widget.tag_ranges(tk.SEL):
                    widget.delete(tk.SEL_FIRST, tk.SEL_LAST)
                widget.insert(tk.INSERT, ch)
                widget.see(tk.INSERT)
                return "break"
            if isinstance(widget, tk.Entry) and str(widget.cget("state")) == tk.NORMAL:
                if widget.selection_present():
                    widget.delete(tk.SEL_FIRST, tk.SEL_LAST)
                widget.insert(tk.INSERT, ch)
                return "break"
        except tk.TclError:
            pass
        return None

    def _trigger_text_decorations_after_input(self, widget: tk.Misc):
        if widget == self.before_text:
            self._schedule_text_decorations("before", self.before_text)
            self._schedule_save_texts()
        elif widget == self.after_text:
            self._schedule_text_decorations("after", self.after_text)
            self._schedule_save_texts()

    def _bind_shortcuts_and_context_menus(self):
        editable_widgets = [
            self.before_text,
            self.after_text,
            self.dir_field.entry,
            self.filter_field.entry,
            self.exclude_field.entry,
        ]
        for widget in editable_widgets:
            try:
                widget.configure(state=tk.NORMAL)
            except tk.TclError:
                pass
            widget.bind("<Button-3>", self._show_text_context_menu)
            widget.bind(
                "<FocusIn>",
                lambda e, w=widget: setattr(self, "_last_editable_widget", w),
                add="+",
            )
            widget.bind("<KeyPress>", self._on_any_key_for_paren, add="+")
            widget.bind(
                "<KeyRelease>",
                lambda e, w=widget: self._safe_ui_after(
                    0, self._trigger_text_decorations_after_input, w
                ),
                add="+",
            )

            def _on_paste_with_check(_e, w=widget):
                def _after_paste():
                    self._trigger_text_decorations_after_input(w)
                    if w == self.before_text:
                        self._maybe_convert_widget_dependent_entities(
                            self.before_text, "貼り付けられた検索テキスト"
                        )
                    elif w == self.after_text:
                        self._maybe_convert_widget_dependent_entities(
                            self.after_text, "貼り付けられた置換後テキスト"
                        )

                self._safe_ui_after(30, _after_paste)

            widget.bind("<<Paste>>", _on_paste_with_check, add="+")

        self.root.bind("<Control-n>", lambda e: self.new_process())
        self.root.bind("<Control-s>", lambda e: self.save_log())
        self.root.bind("<Control-r>", lambda e: self.start_replace())
        self.root.bind("<F5>", lambda e: self.start_search())
        self.root.bind("<Escape>", lambda e: self.request_stop())
        self.root.bind("<F1>", lambda e: self.show_help_dialog())

        for other_w in (
            self.dir_field.entry,
            self.filter_field.entry,
            self.exclude_field.entry,
            self.tree,
        ):
            other_w.bind("<FocusIn>", lambda e: self._apply_auto_sizer("equal"), add="+")

    def _enable_drag_and_drop(self):
        if not hasattr(self, "_dnd_wndprocs"):
            self._dnd_wndprocs = []

        drop_targets: list[tuple[tk.Misc, str]] = [
            (self.dir_field.entry, "dir"),
            (self.before_text, "before_text"),
            (self.after_text, "after_text"),
            (self.tree, "tree"),
        ]

        for widget, kind in drop_targets:
            _install_dropfiles_hook(
                widget=widget,
                kind=kind,
                on_drop_callback=self._handle_dropped_paths,
                keepalive_refs=self._dnd_wndprocs,
            )

    def _maybe_convert_widget_dependent_entities(self, widget: tk.Text, context_label: str):
        if getattr(self, "_in_entity_prompt", False):
            return
        if not self.entity_convert_enabled or not self._is_ui_alive():
            return
        try:
            if not widget.winfo_exists():
                return
            current_text = widget.get("1.0", "end-1c")
        except tk.TclError:
            return

        if not current_text or not find_machine_dependent_chars(current_text):
            return

        self._in_entity_prompt = True
        try:
            converted = self._maybe_convert_dependent_entities(current_text, context_label)
            if converted != current_text:
                self._replace_text_widget_content(widget, converted)
                self.status_msg_var.set(f"{context_label}の機種依存文字を数値文字実体参照へ変換しました")
        finally:
            self._in_entity_prompt = False

    def _maybe_convert_dependent_entities(
        self, text: str, context_label: str, parent_win: tk.Misc | None = None
    ) -> str:
        if not self.entity_convert_enabled or not text:
            return text
        found = find_machine_dependent_chars(text)
        if not found:
            return text

        host = parent_win or self.root
        sample_disp = "、".join(
            f"「{ch}」(U+{ord(ch):04X} -> &#{ord(ch)};)" for ch in found[:8]
        )
        more_note = f"\n（ほか {len(found) - 8} 文字）" if len(found) > 8 else ""
        should_convert = ModernDialog.ask_yes_no(
            host,
            "機種依存文字の文字実体参照変換",
            f"{context_label}に機種依存文字が含まれています。\n"
            f"文字実体参照（&#数値;）へ変換しますか？\n\n"
            f"※ 変換すると元の文字表記から数値参照に変わるため、\n"
            f"   表示や検索文字列の一致に影響する場合があります。\n\n"
            f"該当文字:\n{sample_disp}{more_note}",
            confirm_text="実体参照に変換",
            cancel_text="変換しない",
            variant="primary",
        )
        if not should_convert:
            return text
        return convert_dependent_chars_to_entities(text, found)

    def _handle_dropped_paths(self, paths: list[str], kind: str):
        if not paths or self.is_running:
            return
        first = paths[0]

        if kind == "dir":
            folder = first if os.path.isdir(first) else os.path.dirname(first)
            if folder and os.path.isdir(folder):
                norm_dir = os.path.normpath(folder)
                if not ModernDialog.ask_yes_no(
                    self.root,
                    "対象フォルダの変更確認",
                    f"以下のフォルダを検索対象フォルダに設定しますか？\n\n{norm_dir}",
                    confirm_text="設定する",
                    cancel_text="キャンセル",
                    variant="primary",
                ):
                    return
                self.dir_var.set(norm_dir)
                self._add_history("dir", norm_dir)
                self._load_history_to_combos()
                self._schedule_save_layout()
                self.status_msg_var.set(f"D&D で対象フォルダを指定しました: {norm_dir}")
            return

        if kind in ("before_text", "after_text"):
            target_txt = self.before_text if kind == "before_text" else self.after_text
            target_label = (
                "検索するテキスト" if kind == "before_text" else "置き換えるテキスト"
            )
            if os.path.isfile(first):
                fname = os.path.basename(first)
                has_existing = bool(target_txt.get("1.0", "end-1c").strip())
                overwrite_note = (
                    "\n※ 現在の入力内容は上書きされます。" if has_existing else ""
                )
                if not ModernDialog.ask_yes_no(
                    self.root,
                    "テキスト読込の確認",
                    f"「{target_label}」に以下のファイルを読み込みますか？{overwrite_note}\n\n"
                    f"・ファイル名: {fname}\n"
                    f"・パス: {os.path.normpath(first)}",
                    confirm_text="読み込む",
                    cancel_text="キャンセル",
                    variant="primary",
                ):
                    return
                content, _ = self._read_file_with_encoding(first, "自動判別")
                if content is not None:
                    content = self._maybe_convert_dependent_entities(
                        content, f"ドロップされたファイル「{fname}」"
                    )
                    self._replace_text_widget_content(target_txt, content)
                    line_cnt = content.count("\n") + 1
                    char_cnt = len(content)
                    self.status_msg_var.set(
                        f"D&D でテキストを読み込みました: {fname}（{line_cnt}行 / {char_cnt}文字）"
                    )
                else:
                    ModernDialog.show_error(
                        self.root, "エラー", "ドロップされたファイルの文字コードを判別できませんでした。"
                    )
            return

        dir_candidates = [os.path.normpath(p) for p in paths if os.path.isdir(p)]
        file_candidates = [os.path.normpath(p) for p in paths if os.path.isfile(p)]

        if dir_candidates and not file_candidates:
            norm_dir = dir_candidates[0]
            if not ModernDialog.ask_yes_no(
                self.root,
                "対象フォルダの変更確認",
                f"以下のフォルダを検索対象フォルダに設定しますか？\n\n{norm_dir}",
                confirm_text="設定する",
                cancel_text="キャンセル",
                variant="primary",
            ):
                return
            self.dir_var.set(norm_dir)
            self._add_history("dir", norm_dir)
            self._load_history_to_combos()
            self._schedule_save_layout()
            self.status_msg_var.set(f"D&D で対象フォルダを指定しました: {norm_dir}")
            return

        if file_candidates:
            first_file = file_candidates[0]
            preview_names = "\n".join(
                f"・{os.path.basename(p)}" for p in file_candidates[:8]
            )
            more_note = (
                f"\n（ほか {len(file_candidates) - 8} 件）"
                if len(file_candidates) > 8
                else ""
            )

            if len(file_candidates) == 1:
                load_as_query = ModernDialog.ask_yes_no(
                    self.root,
                    "ファイル内テキストの読込確認",
                    f"ドロップされたファイル「{os.path.basename(first_file)}」の中身を\n"
                    f"「検索するテキスト」に読み込みますか？\n\n"
                    f"※「いいえ」を選ぶと、抽出ファイル一覧への追加操作に進みます。\n\n"
                    f"対象ファイル:\n{first_file}",
                    confirm_text="はい",
                    cancel_text="いいえ",
                    variant="primary",
                )
                if load_as_query:
                    content, _ = self._read_file_with_encoding(first_file, "自動判別")
                    if content is not None:
                        content = self._maybe_convert_dependent_entities(
                            content, f"ファイル「{os.path.basename(first_file)}」"
                        )
                        self._replace_text_widget_content(self.before_text, content)
                        line_cnt = content.count("\n") + 1
                        char_cnt = len(content)
                        self.status_msg_var.set(
                            f"D&D で検索欄に読み込みました: {os.path.basename(first_file)}（{line_cnt}行 / {char_cnt}文字）"
                        )
                    else:
                        ModernDialog.show_error(
                            self.root,
                            "エラー",
                            "ドロップされたファイルの文字コードを判別できませんでした。",
                        )
                    return

            replace_existing = False
            if self.tree.get_children() or self.item_data:
                choice_dlg = ModernDialog(
                    self.root,
                    "一覧への反映方法の選択",
                    f"すでに一覧にファイルがあります。\n"
                    f"ドロップされた {len(file_candidates)} 件をどのように扱いますか？\n\n"
                    f"{preview_names}{more_note}",
                    kind="question",
                    confirm_text="既存に追加",
                    cancel_text="ドロップされた項目のみにする",
                    confirm_variant="primary",
                )
                self.root.wait_window(choice_dlg)
                if choice_dlg.closed_by_x:
                    return
                replace_existing = not bool(choice_dlg.result)
            else:
                if not ModernDialog.ask_yes_no(
                    self.root,
                    "抽出ファイル追加の確認",
                    f"以下の {len(file_candidates)} 件のファイルを一覧に追加しますか？\n\n"
                    f"{preview_names}{more_note}",
                    confirm_text="追加する",
                    cancel_text="キャンセル",
                    variant="primary",
                ):
                    return

            if replace_existing:
                self.clear_file_list()

            added = 0
            enc_opt = self.encoding_var.get()
            norm_search = (
                self.before_text.get("1.0", "end-1c")
                .replace("\r\n", "\n")
                .replace("\r", "\n")
            )
            for p in file_candidates:
                content, det_enc = self._read_file_with_encoding(p, enc_opt)
                if content is not None and det_enc is not None:
                    norm_content = content.replace("\r\n", "\n").replace("\r", "\n")
                    hit_cnt = norm_content.count(norm_search) if norm_search else 0
                    nl_lbl = self._newline_label(self._detect_original_newline(content))
                    try:
                        st = os.stat(p)
                        meta = {"mtime_ns": st.st_mtime_ns, "size": st.st_size}
                    except OSError:
                        meta = None
                    self._append_tree_row(
                        os.path.basename(p),
                        os.path.dirname(p),
                        p,
                        hit_cnt,
                        det_enc,
                        nl_lbl,
                        meta,
                        added_via_dnd=True,
                    )
                    added += 1
            if added > 0:
                if hasattr(self, "tree_title_var"):
                    self.tree_title_var.set("追加ファイル一覧")
                self.status_msg_var.set(f"D&D で {added} 件のファイルを一覧に反映しました")

    def _build_text_history_items(self, widget: tk.Text, category: str) -> list[dict]:
        items = self._get_history(category)
        if not items:
            return [{"label": "（履歴はまだありません）", "disabled": True}]

        result = []
        for text_val in items:
            first_line = text_val.splitlines()[0] if text_val.splitlines() else ""
            if len(first_line) > 36:
                first_line = first_line[:36] + "..."
            line_count = text_val.count("\n") + 1
            suffix = f" ({line_count}行)" if line_count > 1 else ""
            label = f"{first_line}{suffix}"
            result.append(
                {
                    "label": label,
                    "command": lambda v=text_val, w=widget: self._replace_text_widget_content(w, v),
                }
            )
        return result

    def _build_preset_submenu_items(self) -> list[dict]:
        presets = self._get_presets()
        if not presets:
            return [{"label": "（プリセットはまだありません）", "disabled": True}]
        items = []
        for p_item in presets:
            items.append(
                {
                    "label": p_item["name"],
                    "command": lambda item=p_item: self._apply_preset_record(item),
                }
            )
        return items

    def _apply_preset_record(self, preset: dict):
        self._replace_text_widget_content(self.before_text, preset.get("before_text", ""))
        self._replace_text_widget_content(self.after_text, preset.get("after_text", ""))
        pd = bool(preset.get("preserve_dates", False))
        pm = bool(preset.get("preserve_mtime", False)) if pd else False
        pc = bool(preset.get("preserve_ctime", False)) if pd else False
        pa = bool(preset.get("preserve_atime", False)) if pd else False
        any_sub = bool(pm or pc or pa)
        self.preserve_dates_var.set(any_sub)
        self.preserve_mtime_var.set(pm if any_sub else False)
        self.preserve_ctime_var.set(pc if any_sub else False)
        self.preserve_atime_var.set(pa if any_sub else False)
        self._schedule_save_layout()
        self._refresh_undo_redo_buttons()
        self.status_msg_var.set(
            f"プリセット「{preset.get('name', '')}」を反映（{self._get_date_mode_summary()}）"
        )

    def _replace_text_widget_content(self, widget: tk.Text, value: str):
        widget.delete("1.0", tk.END)
        widget.insert("1.0", value)
        self._schedule_save_texts()
        self._refresh_undo_redo_buttons()
        self._apply_text_decorations_all()

    def _show_text_context_menu(self, event):
        widget = event.widget
        widget.focus_set()
        self._last_editable_widget = widget

        is_text_widget = isinstance(widget, tk.Text)
        has_selection = False
        if is_text_widget:
            has_selection = bool(widget.tag_ranges(tk.SEL))
        elif isinstance(widget, tk.Entry):
            has_selection = widget.selection_present()

        has_clipboard = False
        try:
            clip = self.root.clipboard_get()
            has_clipboard = bool(clip)
        except tk.TclError:
            has_clipboard = False

        menu_items: list[dict] = []
        if is_text_widget:
            menu_items.extend(
                [
                    {"label": "元に戻す(U)", "accelerator": "Ctrl+Z", "command": self.edit_undo},
                    {"label": "やり直し(R)", "accelerator": "Ctrl+Y", "command": self.edit_redo},
                    {"type": "separator"},
                ]
            )

        menu_items.extend(
            [
                {
                    "label": "切り取り(T)",
                    "accelerator": "Ctrl+X",
                    "disabled": not has_selection,
                    "command": self.edit_cut,
                },
                {
                    "label": "コピー(C)",
                    "accelerator": "Ctrl+C",
                    "disabled": not has_selection,
                    "command": self.edit_copy,
                },
                {
                    "label": "貼り付け(P)",
                    "accelerator": "Ctrl+V",
                    "disabled": not has_clipboard,
                    "command": self.edit_paste,
                },
                {
                    "label": "削除(D)",
                    "disabled": not has_selection,
                    "command": self.edit_delete,
                },
                {"type": "separator"},
                {"label": "すべて選択(A)", "accelerator": "Ctrl+A", "command": self.edit_select_all},
            ]
        )

        if widget == self.before_text:
            menu_items.extend(
                [
                    {"type": "separator"},
                    {"label": "検索・置換テキストを入れ替え", "command": self.swap_search_replace_texts},
                    {
                        "label": "保存済みの入力履歴から読込",
                        "submenu": self._build_text_history_items(
                            self.before_text, "before_text_hist"
                        ),
                    },
                    {
                        "label": "プリセットから読込",
                        "submenu": self._build_preset_submenu_items(),
                    },
                ]
            )
        elif widget == self.after_text:
            menu_items.extend(
                [
                    {"type": "separator"},
                    {"label": "検索・置換テキストを入れ替え", "command": self.swap_search_replace_texts},
                    {
                        "label": "保存済みの入力履歴から読込",
                        "submenu": self._build_text_history_items(
                            self.after_text, "after_text_hist"
                        ),
                    },
                    {
                        "label": "プリセットから読込",
                        "submenu": self._build_preset_submenu_items(),
                    },
                ]
            )

        popup = ModernPopupMenu(self.root, items=menu_items, min_width=215, bg_outer=self.BG_APP)
        serial = getattr(event, "serial", None)
        popup.show_at(event.x_root, event.y_root, event_serial=serial)
        return "break"

    def _get_active_editable_widget(self):
        w = self.root.focus_get()
        if isinstance(w, (tk.Text, tk.Entry)) or w == self.tree:
            return w
        return self._last_editable_widget

    def edit_undo(self):
        w = self._get_active_editable_widget()
        if isinstance(w, tk.Text):
            try:
                w.edit_undo()
            except tk.TclError:
                pass
        self._refresh_undo_redo_buttons()
        self._apply_text_decorations_all()

    def edit_redo(self):
        w = self._get_active_editable_widget()
        if isinstance(w, tk.Text):
            try:
                w.edit_redo()
            except tk.TclError:
                pass
        self._refresh_undo_redo_buttons()
        self._apply_text_decorations_all()

    def edit_cut(self):
        w = self._get_active_editable_widget()
        if w is not None:
            w.focus_set()
            w.event_generate("<<Cut>>")
            self._safe_ui_after(20, lambda: self._trigger_text_decorations_after_input(w))

    def edit_copy(self):
        w = self._get_active_editable_widget()
        if w is not None:
            w.focus_set()
            w.event_generate("<<Copy>>")

    def edit_paste(self):
        w = self._get_active_editable_widget()
        if w is not None:
            w.focus_set()
            w.event_generate("<<Paste>>")
            self._safe_ui_after(20, lambda: self._trigger_text_decorations_after_input(w))

    def edit_delete(self):
        w = self._get_active_editable_widget()
        if isinstance(w, tk.Text):
            try:
                w.delete(tk.SEL_FIRST, tk.SEL_LAST)
                self._trigger_text_decorations_after_input(w)
            except tk.TclError:
                pass
        elif isinstance(w, tk.Entry):
            if w.selection_present():
                w.delete(tk.SEL_FIRST, tk.SEL_LAST)
        elif w == self.tree:
            self.ctx_delete_selected()

    def edit_select_all(self):
        w = self._get_active_editable_widget()
        if isinstance(w, tk.Text):
            w.focus_set()
            w.tag_add(tk.SEL, "1.0", "end-1c")
            w.mark_set(tk.INSERT, "end-1c")
            w.see(tk.INSERT)
        elif isinstance(w, tk.Entry):
            w.focus_set()
            w.selection_range(0, tk.END)
            w.icursor(tk.END)
        elif w == self.tree:
            self.ctx_select_all()

    def _on_tree_delete_key(self, _event):
        self.ctx_delete_selected()
        return "break"

    def _on_tree_select_all_key(self, _event):
        self.ctx_select_all()
        return "break"

    def _on_tree_invert_selection_key(self, _event):
        self.ctx_invert_selection()
        return "break"

    def _on_tree_check_all_key(self, _event):
        self.ctx_check_all()
        return "break"

    def _on_tree_invert_checked_key(self, _event):
        self.ctx_invert_checked()
        return "break"

    def _on_tree_right_click(self, event):
        region = self.tree.identify("region", event.x, event.y)
        if region == "heading":
            self.open_column_settings_dialog()
            return
        has_rows = bool(self.tree.get_children())
        if not has_rows:
            return

        has_sel = bool(self.tree.selection())
        items = [
            {"label": "すべてチェックを入れる", "disabled": not has_rows, "command": self.ctx_check_all},
            {
                "label": "チェック済みの行をリストから除外",
                "disabled": not has_rows,
                "command": self.ctx_delete_checked,
            },
            {
                "label": "チェック状態をすべて反転",
                "disabled": not has_rows,
                "command": self.ctx_invert_checked,
            },
            {"type": "separator"},
            {"label": "すべての行を選択", "disabled": not has_rows, "command": self.ctx_select_all},
            {
                "label": "選択中の行をリストから除外",
                "disabled": not has_sel,
                "command": self.ctx_delete_selected,
            },
            {
                "label": "行の選択状態を反転",
                "disabled": not has_rows,
                "command": self.ctx_invert_selection,
            },
            {"type": "separator"},
            {
                "label": "選択中の行にチェックを入れる",
                "disabled": not has_sel,
                "command": self.ctx_check_selected,
            },
            {
                "label": "選択中の行のチェックを外す",
                "disabled": not has_sel,
                "command": self.ctx_uncheck_selected,
            },
            {
                "label": "選択中の行のチェックを反転",
                "disabled": not has_sel,
                "command": self.ctx_invert_selected_check,
            },
            {"type": "separator"},
            {"label": "表示項目の調整...", "command": self.open_column_settings_dialog},
            {"label": "列幅を初期値に戻す", "command": self.reset_column_widths},
        ]
        popup = ModernPopupMenu(self.root, items=items, min_width=240, bg_outer=self.BG_APP)
        serial = getattr(event, "serial", None)
        popup.show_at(event.x_root, event.y_root, event_serial=serial)

    def _on_tree_click(self, event):
        region = self.tree.identify("region", event.x, event.y)
        col = self.tree.identify_column(event.x)
        item_id = self.tree.identify_row(event.y)

        if not item_id or item_id not in self.item_data:
            return

        shift_pressed = bool(event.state & 0x0001)
        ctrl_pressed = bool(event.state & 0x0004)

        if region == "tree" or (region == "cell" and col == "#0"):
            all_items = list(self.tree.get_children())
            selected = set(self.tree.selection())

            if shift_pressed and self.last_anchor_item in all_items:
                idx1 = all_items.index(self.last_anchor_item)
                idx2 = all_items.index(item_id)
                start_idx, end_idx = min(idx1, idx2), max(idx1, idx2)
                range_items = all_items[start_idx : end_idx + 1]

                self.tree.selection_set(range_items)
                self.tree.focus(item_id)
                target_state = not self.item_data[item_id]["checked"]
                for iid in range_items:
                    self._toggle_check(iid, target_state)
                return "break"

            if ctrl_pressed:
                if item_id not in selected:
                    self.tree.selection_add(item_id)
                self.tree.focus(item_id)
                self.last_anchor_item = item_id
                self._toggle_check(item_id)
                return "break"

            self.last_anchor_item = item_id
            if item_id in selected and len(selected) > 1:
                target_state = not self.item_data[item_id]["checked"]
                for iid in selected:
                    self._toggle_check(iid, target_state)
                return "break"

            self.tree.selection_set(item_id)
            self.tree.focus(item_id)
            self._toggle_check(item_id)
            return "break"

        if not shift_pressed:
            self.last_anchor_item = item_id

    def _on_tree_space(self, _event):
        selected = self.tree.selection()
        if not selected:
            return "break"

        focused = self.tree.focus()
        ref_item = focused if (focused in selected and focused in self.item_data) else selected[0]
        if ref_item not in self.item_data:
            return "break"

        target_state = not self.item_data[ref_item]["checked"]
        for iid in selected:
            if iid in self.item_data:
                self._toggle_check(iid, target_state)
        return "break"

    def _on_tree_double_click(self, event):
        region = self.tree.identify("region", event.x, event.y)
        col = self.tree.identify_column(event.x)
        if region == "tree" or (region == "cell" and col == "#0"):
            return
        item_id = self.tree.identify_row(event.y)
        if not item_id or item_id not in self.item_data:
            return

        full_path = self.item_data[item_id]["full_path"]
        if not os.path.isfile(full_path):
            ModernDialog.show_warning(self.root, "確認", f"ファイルが見つかりません:\n{full_path}")
            return

        self._open_target_file(full_path)

    @staticmethod
    def _parse_extra_args(raw_args: str) -> tuple[list[str], str | None]:
        cleaned = (raw_args or "").strip()
        if not cleaned:
            return [], None
        try:
            tokens = shlex.split(cleaned, posix=False)
            unquoted = [
                t[1:-1] if len(t) >= 2 and t[0] == t[-1] and t[0] in ('"', "'") else t
                for t in tokens
            ]
            return unquoted, None
        except ValueError as exc:
            return cleaned.split(), str(exc)

    def _build_editor_command(
        self, exe: str, extra_args: str, filepath: str
    ) -> tuple[list[str], str | None]:
        parsed_args, parse_err = self._parse_extra_args(extra_args)
        cmd: list[str] = [exe]
        replaced_placeholder = False
        for arg in parsed_args:
            if "{filepath}" in arg:
                cmd.append(arg.replace("{filepath}", filepath))
                replaced_placeholder = True
            else:
                cmd.append(arg)
        if not replaced_placeholder:
            cmd.append(filepath)
        return cmd, parse_err

    def _open_target_file(self, filepath: str):
        try:
            if self.exec_option_enabled and self.exec_program_path.strip():
                exe = self.exec_program_path.strip()
                if not os.path.isfile(exe):
                    ModernDialog.show_error(
                        self.root, "エラー", f"指定された外部エディタが見つかりません:\n{exe}"
                    )
                    return
                cmd, parse_err = self._build_editor_command(exe, self.exec_extra_args, filepath)
                if parse_err:
                    ModernDialog.show_warning(
                        self.root,
                        "引数解釈の注意",
                        f"起動オプション引数の引用符解釈に警告があります（{parse_err}）。\n"
                        "分割された引数で起動を試みます。",
                    )
                subprocess.Popen(cmd, shell=False)
            else:
                if hasattr(os, "startfile"):
                    os.startfile(filepath)
                elif sys.platform == "darwin":
                    subprocess.Popen(["open", filepath])
                else:
                    subprocess.Popen(["xdg-open", filepath])
        except Exception as exc:
            ModernDialog.show_error(self.root, "起動エラー", f"ファイルを開けませんでした:\n{exc}")

    def _toggle_check(self, item_id: str, force_state: bool | None = None):
        if item_id not in self.item_data:
            return
        info = self.item_data[item_id]
        new_state = (not info["checked"]) if force_state is None else force_state
        info["checked"] = new_state
        self.tree.item(item_id, image=self.img_checked if new_state else self.img_unchecked)

    def ctx_check_all(self):
        for item_id in self.tree.get_children():
            self._toggle_check(item_id, True)

    def ctx_delete_checked(self):
        checked_ids = [
            item_id
            for item_id in self.tree.get_children()
            if self.item_data.get(item_id, {}).get("checked")
        ]
        if not checked_ids:
            return
        if not ModernDialog.ask_yes_no(
            self.root,
            "チェック済み項目の除外確認",
            f"チェックが入っている {len(checked_ids)} 件の行を一覧から除外しますか？",
            confirm_text="除外する",
            cancel_text="キャンセル",
        ):
            return
        for item_id in checked_ids:
            if self.last_anchor_item == item_id:
                self.last_anchor_item = None
            self.item_data.pop(item_id, None)
            self.tree.delete(item_id)
        self._refresh_row_stripes()
        self._update_count_status()
        self._safe_ui_after(10, self._refresh_tree_scrollbars)

    def ctx_invert_checked(self):
        for item_id in self.tree.get_children():
            self._toggle_check(item_id)

    def ctx_select_all(self):
        self.tree.selection_set(self.tree.get_children())

    def ctx_delete_selected(self):
        selected_ids = [
            item_id for item_id in self.tree.selection() if item_id in self.item_data
        ]
        if not selected_ids:
            return
        if not ModernDialog.ask_yes_no(
            self.root,
            "選択項目の除外確認",
            f"選択中の {len(selected_ids)} 件の行を一覧から除外しますか？",
            confirm_text="除外する",
            cancel_text="キャンセル",
        ):
            return
        for item_id in selected_ids:
            if self.last_anchor_item == item_id:
                self.last_anchor_item = None
            self.item_data.pop(item_id, None)
            self.tree.delete(item_id)
        self._refresh_row_stripes()
        self._update_count_status()
        self._safe_ui_after(10, self._refresh_tree_scrollbars)

    def ctx_invert_selection(self):
        all_items = set(self.tree.get_children())
        selected = set(self.tree.selection())
        self.tree.selection_set(list(all_items - selected))

    def ctx_check_selected(self):
        for item_id in self.tree.selection():
            self._toggle_check(item_id, True)

    def ctx_uncheck_selected(self):
        for item_id in self.tree.selection():
            self._toggle_check(item_id, False)

    def ctx_invert_selected_check(self):
        for item_id in self.tree.selection():
            self._toggle_check(item_id)

    def open_preset_dialog(self):
        dlg = tk.Toplevel(self.root)
        dlg.title("置換プリセット管理")
        dlg.geometry("520x380")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        font_norm = ("Meiryo UI", 9)
        name_var = tk.StringVar()

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=14)
        frame.pack(fill=tk.BOTH, expand=True)

        tk.Label(
            frame,
            text="プリセット名（現在の検索・置換テキストと日付保持設定を保存）",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=("Meiryo UI", 8),
        ).pack(anchor="w")

        save_row = tk.Frame(frame, bg=self.BG_CARD)
        save_row.pack(fill=tk.X, pady=(2, 4))

        name_field = RoundedField(
            save_row, bg_outer=self.BG_CARD, bg_field=self.BG_SURFACE, radius=7, height=28
        )
        name_field.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 6))
        name_entry = tk.Entry(
            name_field.inner,
            textvariable=name_var,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
        )
        name_entry.pack(fill=tk.BOTH, expand=True)
        name_entry.bind("<FocusIn>", lambda _e: name_field.set_focus(True))
        name_entry.bind("<FocusOut>", lambda _e: name_field.set_focus(False))

        tk.Label(
            frame,
            text=f"保存対象の日付保持: {self._get_date_mode_summary()}",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=("Meiryo UI", 8),
        ).pack(anchor="w", pady=(0, 8))

        tk.Label(
            frame,
            text="保存済みプリセット一覧",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=("Meiryo UI", 8),
        ).pack(anchor="w", pady=(0, 2))

        lb = tk.Listbox(
            frame,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            selectbackground="#eff6ff",
            selectforeground=self.ACCENT_BLUE,
            relief=tk.SOLID,
            bd=1,
            height=9,
        )
        lb.pack(fill=tk.BOTH, expand=True, pady=(0, 10))

        preset_cache: list[dict] = []

        def refresh_list():
            nonlocal preset_cache
            lb.delete(0, tk.END)
            preset_cache = self._get_presets()
            for p_item in preset_cache:
                b_txt = p_item.get("before_text", "")
                a_txt = p_item.get("after_text", "")
                b_one = b_txt.splitlines()[0] if b_txt.splitlines() else "(空)"
                a_one = a_txt.splitlines()[0] if a_txt.splitlines() else "(空)"
                if not p_item.get("preserve_dates"):
                    d_lbl = "日付:オフ"
                else:
                    parts = []
                    if p_item.get("preserve_mtime"):
                        parts.append("変更")
                    if p_item.get("preserve_ctime"):
                        parts.append("作成")
                    if p_item.get("preserve_atime"):
                        parts.append("アクセス")
                    d_lbl = f"日付:{'+'.join(parts) or '対象なし'}"
                lb.insert(
                    tk.END,
                    f"{p_item['name']}   [{b_one[:14]} -> {a_one[:14]}]   ({d_lbl})",
                )

        def on_select_lb(_e):
            sel = lb.curselection()
            if sel and sel[0] < len(preset_cache):
                name_var.set(preset_cache[sel[0]]["name"])

        lb.bind("<<ListboxSelect>>", on_select_lb)

        def save_current():
            pname = name_var.get().strip()
            if not pname:
                ModernDialog.show_warning(dlg, "確認", "プリセット名を入力してください。")
                return
            b_str = self.before_text.get("1.0", "end-1c")
            a_str = self.after_text.get("1.0", "end-1c")
            if not b_str:
                ModernDialog.show_warning(
                    dlg, "確認", "「検索するテキスト」を入力してから保存してください。"
                )
                return
            eff_m, eff_c, eff_a = self._get_effective_date_flags()
            self._save_preset_to_db(
                pname,
                b_str,
                a_str,
                preserve_dates=bool(self.preserve_dates_var.get() and (eff_m or eff_c or eff_a)),
                preserve_mtime=eff_m,
                preserve_ctime=eff_c,
                preserve_atime=eff_a,
            )
            refresh_list()

        def load_selected():
            sel = lb.curselection()
            if not sel or sel[0] >= len(preset_cache):
                ModernDialog.show_warning(dlg, "確認", "読み込むプリセットを選択してください。")
                return
            self._apply_preset_record(preset_cache[sel[0]])
            dlg.destroy()

        def delete_selected():
            sel = lb.curselection()
            if not sel or sel[0] >= len(preset_cache):
                return
            pname = preset_cache[sel[0]]["name"]
            if ModernDialog.ask_yes_no(
                dlg,
                "プリセット削除",
                f"プリセット「{pname}」を削除しますか？",
                confirm_text="削除",
                cancel_text="キャンセル",
            ):
                self._delete_preset_from_db(pname)
                name_var.set("")
                refresh_list()

        RoundedButton(
            save_row,
            text="現在内容を保存",
            command=save_current,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=104,
            height=28,
            radius=7,
            font=("Meiryo UI", 8, "bold"),
        ).pack(side=tk.LEFT)

        refresh_list()

        btn_row = tk.Frame(frame, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X)

        RoundedButton(
            btn_row,
            text="削除",
            command=delete_selected,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=72,
            height=28,
            radius=7,
        ).pack(side=tk.LEFT)

        RoundedButton(
            btn_row,
            text="閉じる",
            command=dlg.destroy,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=76,
            height=28,
            radius=7,
        ).pack(side=tk.RIGHT)

        RoundedButton(
            btn_row,
            text="反映して閉じる",
            command=load_selected,
            bg_outer=self.BG_CARD,
            variant="success",
            width=106,
            height=28,
            radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT, padx=(0, 6))

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")

    def _describe_query_diff_notes(self, search_str: str, replace_str: str) -> list[str]:
        notes: list[str] = []
        if search_str != replace_str:
            if search_str.strip() == replace_str.strip():
                notes.append("前後の空白・改行のみが異なります。")
            has_half_sp = (" " in search_str) or (" " in replace_str)
            has_full_sp = ("\u3000" in search_str) or ("\u3000" in replace_str)
            if has_half_sp and has_full_sp:
                notes.append("半角スペースと全角スペースが混在しています。")
            if ("\r\n" in search_str) != ("\r\n" in replace_str):
                notes.append("検索語と置換語で改行コードが異なります。")
        for ch in search_str + replace_str:
            if is_graphical_special_char(ch) is not None:
                notes.append("絵文字または特殊文字が含まれています。")
                break
        return notes

    def _find_incompatible_encoding_chars(
        self, text: str, targets: list[tuple[str, dict]], enc_option: str
    ) -> list[tuple[str, str]]:
        if not text:
            return []
        enc_map = {
            "UTF-8": "utf-8",
            "UTF-8 (BOM付)": "utf-8-sig",
            "Shift_JIS (CP932)": "cp932",
            "EUC-JP": "euc_jp",
        }
        candidate_encs: set[str] = set()
        if enc_option in enc_map:
            candidate_encs.add(enc_map[enc_option])
        else:
            for _, info in targets:
                det = info.get("encoding")
                if det and det in ("cp932", "euc_jp"):
                    candidate_encs.add(det)

        issues: list[tuple[str, str]] = []
        seen_pairs: set[tuple[str, str]] = set()
        for enc_name in sorted(candidate_encs):
            for ch in text:
                if ch in ("\r", "\n"):
                    continue
                try:
                    ch.encode(enc_name)
                except UnicodeEncodeError:
                    pair = (ch, enc_name)
                    if pair not in seen_pairs:
                        seen_pairs.add(pair)
                        issues.append(pair)
        return issues

    def open_replace_preview_dialog(self, proceed_to_replace: bool = False):
        if self.is_running:
            return
        targets = [
            (item_id, info)
            for item_id, info in self.item_data.items()
            if info["checked"] and os.path.isfile(info["full_path"])
        ]
        if not targets:
            ModernDialog.show_warning(
                self.root, "確認", "プレビュー対象のファイルがチェックされていません。"
            )
            return

        search_str = self.before_text.get("1.0", "end-1c")
        replace_str = self.after_text.get("1.0", "end-1c")
        if not search_str:
            ModernDialog.show_warning(self.root, "確認", "「検索するテキスト」を入力してください。")
            return

        compiled_pat, reg_err = self._prepare_search_matcher(search_str)
        if reg_err:
            ModernDialog.show_error(self.root, "正規表現エラー", reg_err)
            return

        norm_search = search_str.replace("\r\n", "\n").replace("\r", "\n")
        norm_replace = replace_str.replace("\r\n", "\n").replace("\r", "\n")
        enc_option = self.encoding_var.get()
        nl_choice = self.newline_var.get()

        file_diffs: list[dict] = []
        preview_files = 0
        preview_hits = 0

        def _line_index_at(text: str, char_pos: int) -> int:
            return text.count("\n", 0, max(0, char_pos))

        for _, info in targets:
            full_path = info["full_path"]
            content, _ = self._read_file_with_encoding(full_path, enc_option)
            if content is None:
                continue

            original_nl = self._detect_original_newline(content)
            norm_content = content.replace("\r\n", "\n").replace("\r", "\n")
            cnt, replaced_norm, rep_err = count_and_replace_text(
                norm_content=norm_content,
                search_str=norm_search,
                replace_str=norm_replace,
                regex_enabled=self.regex_enabled,
                regex_mode=self.regex_mode,
                regex_multiline=self.regex_multiline,
                regex_dotall=self.regex_dotall,
                regex_ignorecase=self.regex_ignorecase,
                compiled_pattern=compiled_pat,
            )
            if rep_err:
                ModernDialog.show_error(self.root, "正規表現置換エラー", rep_err)
                return
            if cnt <= 0:
                continue

            final_content = self._apply_target_newline(replaced_norm, original_nl, nl_choice)
            if final_content == content:
                continue

            preview_files += 1
            preview_hits += cnt

            orig_lines = norm_content.splitlines(keepends=False)
            new_lines = replaced_norm.splitlines(keepends=False)
            hit_entries: list[dict] = []

            mode_key = regex_mode_to_key(self.regex_mode)
            use_search_regex = bool(
                self.regex_enabled and mode_key in (REGEX_MODE_SEARCH_ONLY, REGEX_MODE_BOTH)
            )
            use_replace_regex = bool(
                self.regex_enabled and mode_key in (REGEX_MODE_REPLACE_ONLY, REGEX_MODE_BOTH)
            )

            if use_search_regex and compiled_pat is not None:
                expanded_repl = (
                    _prepare_regex_sub_template(
                        _unescape_replacement_text(norm_replace)
                    )
                    if use_replace_regex
                    else norm_replace.replace("\\", "\\\\")
                )
                hit_idx = 0
                for m in compiled_pat.finditer(norm_content):
                    pos, end_pos = m.start(), m.end()
                    orig_start_line = _line_index_at(norm_content, pos)
                    orig_end_line = _line_index_at(norm_content, end_pos)
                    try:
                        sub_val = m.expand(expanded_repl)
                    except re.error:
                        sub_val = norm_replace
                    sub_lines = sub_val.splitlines(keepends=False) if sub_val else [""]

                    hit_lines: list[tuple[str, str | None]] = []
                    for l_i in range(orig_start_line, min(orig_end_line + 1, len(orig_lines))):
                        hit_lines.append((f"  L{l_i + 1:>4} - : {orig_lines[l_i]}\n", "prev_del"))
                    for s_i, s_line in enumerate(sub_lines):
                        hit_lines.append((f"  L{orig_start_line + 1 + s_i:>4} + : {s_line}\n", "prev_add"))

                    if hit_lines:
                        hit_entries.append(
                            {
                                "label": f"  [一致 #{hit_idx + 1} (L{orig_start_line + 1})]\n",
                                "lines": hit_lines,
                            }
                        )
                    hit_idx += 1
            else:
                start_pos = 0
                hit_idx = 0
                while True:
                    pos = norm_content.find(norm_search, start_pos)
                    if pos == -1:
                        break
                    end_pos = pos + len(norm_search)

                    orig_start_line = _line_index_at(norm_content, pos)
                    orig_end_line = _line_index_at(norm_content, end_pos)

                    new_pos = pos + hit_idx * (len(norm_replace) - len(norm_search))
                    new_end_pos = new_pos + len(norm_replace)
                    new_start_line = _line_index_at(replaced_norm, new_pos)
                    new_end_line = _line_index_at(replaced_norm, new_end_pos)

                    hit_lines = []
                    for l_i in range(orig_start_line, min(orig_end_line + 1, len(orig_lines))):
                        hit_lines.append((f"  L{l_i + 1:>4} - : {orig_lines[l_i]}\n", "prev_del"))
                    for l_j in range(new_start_line, min(new_end_line + 1, len(new_lines))):
                        hit_lines.append((f"  L{l_j + 1:>4} + : {new_lines[l_j]}\n", "prev_add"))

                    if hit_lines:
                        hit_entries.append(
                            {
                                "label": f"  [一致 #{hit_idx + 1} (L{orig_start_line + 1})]\n",
                                "lines": hit_lines,
                            }
                        )

                    start_pos = end_pos
                    hit_idx += 1

            if not hit_entries:
                matcher = difflib.SequenceMatcher(None, orig_lines, new_lines, autojunk=False)
                fb_lines: list[tuple[str, str | None]] = []
                for tag, i1, i2, j1, j2 in matcher.get_opcodes():
                    if tag == "equal":
                        continue
                    if tag in ("replace", "delete"):
                        for idx in range(i1, i2):
                            fb_lines.append((f"  L{idx + 1:>4} - : {orig_lines[idx]}\n", "prev_del"))
                    if tag in ("replace", "insert"):
                        for jdx in range(j1, j2):
                            fb_lines.append((f"  L{jdx + 1:>4} + : {new_lines[jdx]}\n", "prev_add"))
                if fb_lines:
                    hit_entries.append({"label": "  [差分]\n", "lines": fb_lines})

            file_diffs.append(
                {
                    "header": f"■ {os.path.basename(full_path)}  ({cnt} 箇所)  [{full_path}]\n",
                    "hits": hit_entries,
                }
            )

        dlg = tk.Toplevel(self.root)
        dlg.title("置換前プレビュー")
        dlg.geometry("780x540")
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=16, pady=14)
        frame.pack(fill=tk.BOTH, expand=True)

        lang_label = self.active_syntax_specs.get(self.syntax_language, {}).get(
            "label", self.syntax_language.upper()
        )
        summary_text = (
            f"変更予定: {preview_files} ファイル / 合計 {preview_hits} 箇所"
            + ("  ※ 置換後は空文字（削除）です" if replace_str == "" else "")
            + (f"  [ハイライト: {lang_label}]" if self.syntax_highlight_enabled else "")
        )
        tk.Label(
            frame,
            text=summary_text,
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 3))

        diff_notes = self._describe_query_diff_notes(search_str, replace_str)
        if diff_notes:
            tk.Label(
                frame,
                text="差分チェック: " + " / ".join(diff_notes),
                bg=self.BG_CARD,
                fg="#b45309",
                font=("Meiryo UI", 8),
            ).pack(anchor="w", pady=(0, 4))

        legend_row = tk.Frame(frame, bg=self.BG_CARD)
        legend_row.pack(fill=tk.X, pady=(0, 6))
        tk.Label(
            legend_row,
            text="■ 置換前（削除/対象）",
            bg="#fee2e2",
            fg="#b91c1c",
            font=("Meiryo UI", 8, "bold"),
            padx=6,
            pady=1,
        ).pack(side=tk.LEFT, padx=(0, 6))
        tk.Label(
            legend_row,
            text="■ 置換後（追加/変更）",
            bg="#dcfce7",
            fg="#15803d",
            font=("Meiryo UI", 8, "bold"),
            padx=6,
            pady=1,
        ).pack(side=tk.LEFT, padx=(0, 6))
        if self.special_glyph_enabled:
            tk.Label(
                legend_row,
                text="■ 絵文字・特殊文字強調",
                bg="#fef3c7",
                fg="#b45309",
                font=("Meiryo UI", 8, "bold"),
                padx=6,
                pady=1,
            ).pack(side=tk.LEFT, padx=(0, 10))

        show_all_var = tk.BooleanVar(value=False)

        txt_wrap = RoundedField(
            frame,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            radius=8,
            height=None,
            pad_x=2,
            pad_y=2,
        )
        txt_wrap.pack(fill=tk.BOTH, expand=True, pady=(0, 12))
        txt, _, _ = self._create_scrolled_text(txt_wrap.inner, self.BG_SURFACE)

        txt.tag_configure(
            "prev_header",
            foreground="#1e293b",
            font=("Meiryo UI", self.editor_font_size, "bold"),
        )
        txt.tag_configure("prev_hit_lbl", foreground="#2563eb", font=("Meiryo UI", 8, "bold"))
        txt.tag_configure("prev_del", background="#fee2e2", foreground="#991b1b")
        txt.tag_configure("prev_add", background="#dcfce7", foreground="#166534")
        txt.tag_configure("prev_muted", foreground="#64748b")

        def render_preview_body(*_):
            txt.config(state=tk.NORMAL)
            txt.delete("1.0", tk.END)

            if not file_diffs:
                txt.insert("1.0", "置換対象の変更箇所はありません。")
            else:
                show_all = show_all_var.get()
                partial_line_limit = 5
                for f_item in file_diffs:
                    h_pos = txt.index("end-1c")
                    txt.insert("end-1c", f_item["header"])
                    txt.tag_add("prev_header", h_pos, "end-1c")

                    for h_entry in f_item["hits"]:
                        lbl_pos = txt.index("end-1c")
                        txt.insert("end-1c", h_entry["label"])
                        txt.tag_add("prev_hit_lbl", lbl_pos, "end-1c")

                        lines = h_entry["lines"]
                        shown_lines = lines if show_all else lines[:partial_line_limit]
                        for seg_text, seg_tag in shown_lines:
                            s_pos = txt.index("end-1c")
                            txt.insert("end-1c", seg_text)
                            e_pos = txt.index("end-1c")
                            if seg_tag:
                                txt.tag_add(seg_tag, s_pos, e_pos)

                        if not show_all and len(lines) > partial_line_limit:
                            rem = len(lines) - partial_line_limit
                            m_pos = txt.index("end-1c")
                            txt.insert(
                                "end-1c",
                                f"    ...（この箇所の残り {rem} 行は省略：「全差分を表示」で全件表示）\n",
                            )
                            txt.tag_add("prev_muted", m_pos, "end-1c")

                    txt.insert("end-1c", "\n")

            self._apply_syntax_highlight_to_text(txt)
            self._apply_graphical_glyphs_to_text(txt)
            for tag_name in ("prev_header", "prev_hit_lbl", "prev_muted"):
                txt.tag_raise(tag_name)
            txt.tag_raise("prev_del")
            txt.tag_raise("prev_add")
            if self.special_glyph_enabled:
                txt.tag_raise("gfx_emoji")
                txt.tag_raise("gfx_ext_glyph")
            txt.config(state=tk.DISABLED)

        ModernCheckbutton(
            legend_row,
            text="全差分を表示",
            variable=show_all_var,
            bg_outer=self.BG_CARD,
            command=render_preview_body,
            font=("Meiryo UI", 8, "bold"),
        ).pack(side=tk.RIGHT)

        render_preview_body()

        btn_row = tk.Frame(frame, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X)

        RoundedButton(
            btn_row,
            text="閉じる",
            command=dlg.destroy,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=84,
            height=30,
            radius=8,
        ).pack(side=tk.RIGHT)

        def exec_from_preview():
            dlg.destroy()
            self._execute_replace_worker(targets, search_str, replace_str)

        if proceed_to_replace or preview_files > 0:
            RoundedButton(
                btn_row,
                text="この内容で置換実行",
                command=exec_from_preview,
                bg_outer=self.BG_CARD,
                variant="success",
                width=136,
                height=30,
                radius=8,
                font=("Meiryo UI", 9, "bold"),
            ).pack(side=tk.RIGHT, padx=(0, 8))

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")

    def _get_backup_root_dir(self) -> str:
        raw = "" if is_temp_path(self.backup_dir_path) else self.backup_dir_path.strip()
        if raw:
            if not os.path.isabs(raw):
                base = get_user_app_data_dir() if self.uses_user_settings_dir else self.app_base_dir
                return os.path.normpath(os.path.join(base, raw))
            return os.path.normpath(raw)
        if self.uses_user_settings_dir:
            return get_user_backup_dir()
        return os.path.normpath(os.path.join(self.app_base_dir, "backups"))

    def _is_backup_managed_folder_name(self, folder_name: str) -> bool:
        return folder_name.startswith(_BACKUP_FOLDER_PREFIX)

    def _prune_old_backups(self, backup_root: str, max_gens: int | None = None):
        gens = self.backup_max_gens if max_gens is None else max_gens
        if gens <= 0 or not os.path.isdir(backup_root):
            return
        try:
            managed_dirs: list[str] = []
            for d in os.listdir(backup_root):
                if not self._is_backup_managed_folder_name(d):
                    continue
                full_d = os.path.join(backup_root, d)
                if os.path.isdir(full_d):
                    managed_dirs.append(full_d)

            managed_dirs.sort(
                key=lambda p: (os.path.getmtime(p), os.path.basename(p)), reverse=True
            )
            for old_dir in managed_dirs[gens:]:
                shutil.rmtree(old_dir, ignore_errors=True)
        except OSError:
            pass

    def _compute_backup_relative_path(self, full_path: str, base_root: str | None = None) -> str:
        abs_file = os.path.abspath(full_path)
        search_root_raw = (base_root or "").strip()
        if search_root_raw:
            try:
                abs_search_root = os.path.abspath(os.path.normpath(search_root_raw))
                common = os.path.commonpath([abs_search_root, abs_file])
                if os.path.normcase(common) == os.path.normcase(abs_search_root):
                    rel = os.path.relpath(abs_file, abs_search_root)
                    if rel and rel != "." and not rel.startswith(".."):
                        return rel
            except ValueError:
                pass

        drive, tail = os.path.splitdrive(abs_file)
        safe_drive = f"drive_{drive[0]}" if drive else ""
        clean_tail = tail.lstrip("/\\")
        return os.path.join(safe_drive, clean_tail) if safe_drive else clean_tail

    def _handle_backup_write_failure(self, failed_dir: str, exc: OSError) -> str | None:
        user_bk = get_user_backup_dir()
        same_dir = os.path.normcase(os.path.abspath(failed_dir)) == os.path.normcase(
            os.path.abspath(user_bk)
        )
        if not same_dir and is_dir_writable(user_bk):
            use_user = ModernDialog.ask_yes_no(
                self.root,
                "バックアップ保存先の切替確認",
                f"バックアップ先への保存に失敗しました（{exc}）。\n"
                f"指定先:\n{failed_dir}\n\n"
                f"ユーザー領域のバックアップフォルダへ退避して続行しますか？\n"
                f"退避先:\n{user_bk}",
                confirm_text="ユーザー領域に保存",
                cancel_text="バックアップなしで続行",
            )
            if use_user:
                self.backup_dir_path = user_bk
                return user_bk

        ModernDialog.show_warning(
            self.root,
            "バックアップ未保存の警告",
            f"バックアップを作成できませんでした（{exc}）。\n"
            "元ファイルのバックアップなしで置換処理を続行します。",
        )
        return None

    def _create_backup_if_enabled(
        self,
        full_path: str,
        run_folder_name: str,
        base_root: str | None = None,
        backup_root_override: str | None = None,
    ) -> str | None:
        base_backup = backup_root_override or self._get_backup_root_dir()
        rel_path = self._compute_backup_relative_path(full_path, base_root=base_root)
        try:
            dest_path = os.path.join(base_backup, run_folder_name, rel_path)
            os.makedirs(os.path.dirname(dest_path), exist_ok=True)
            shutil.copy2(full_path, dest_path)
            return base_backup
        except OSError as exc:
            fallback_root = self._handle_backup_write_failure(base_backup, exc)
            if not fallback_root:
                return None
            try:
                dest_path = os.path.join(fallback_root, run_folder_name, rel_path)
                os.makedirs(os.path.dirname(dest_path), exist_ok=True)
                shutil.copy2(full_path, dest_path)
                return fallback_root
            except OSError:
                return None

    def _write_backup_metadata(
        self,
        run_folder_name: str,
        search_root: str,
        search_str: str,
        replace_str: str,
        backed_up_records: list[dict],
        stopped: bool,
        memo: str = "",
        backup_root_override: str | None = None,
        filter_text: str = "",
        exclude_text: str = "",
        encoding_text: str = "",
        newline_text: str = "",
        date_summary: str = "",
        eff_m: bool = False,
        eff_c: bool = False,
        eff_a: bool = False,
    ):
        if not backed_up_records:
            return
        base_backup = backup_root_override or self._get_backup_root_dir()
        dest_root = os.path.join(base_backup, run_folder_name)
        try:
            os.makedirs(dest_root, exist_ok=True)
            info_path = os.path.join(dest_root, "backup_info.txt")
            json_meta_path = os.path.join(dest_root, "backup_manifest.json")

            now_str = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            manifest = {
                "version": APP_VERSION,
                "folder_name": run_folder_name,
                "created_at": now_str,
                "memo": memo.strip(),
                "stopped": bool(stopped),
                "search_root": search_root,
                "backup_root": base_backup,
                "entries": [
                    {
                        "rel_path": rec["rel_path"],
                        "full_path": rec["full_path"],
                        "count": rec["count"],
                    }
                    for rec in backed_up_records
                ],
            }
            with open(json_meta_path, "w", encoding="utf-8") as jf:
                json.dump(manifest, jf, ensure_ascii=False, indent=2)

            lines = [
                "=== MultiTextReplacer バックアップ処理情報 ===",
                f"バックアップフォルダ: {run_folder_name}",
                f"作成日時: {now_str}",
                f"メモ: {memo.strip() or '(なし)'}",
                f"処理状態: {'中断あり' if stopped else '完了'}",
                f"検索対象フォルダ: {search_root or '(未指定)'}",
                f"バックアップ保存先: {base_backup}",
                f"ファイル名フィルタ: {filter_text}",
                f"除外パターン: {exclude_text}",
                f"読み込み文字コード: {encoding_text}",
                f"保存時の改行コード: {newline_text}",
                f"{date_summary} (更新日時: {'有効' if eff_m else '無効'}, 作成日時: {'有効' if eff_c else '無効'}, アクセス日時: {'有効' if eff_a else '無効'})",
                f"バックアップ済みファイル数: {len(backed_up_records)} 件",
                "",
                "--- [検索するテキスト] ---",
                search_str,
                "",
                "--- [置き換えるテキスト] ---",
                replace_str,
                "",
                "--- [バックアップファイル一覧（相対パス / 元パス / 置換個数）] ---",
            ]
            for rec in backed_up_records:
                lines.append(
                    f"  - {rec['rel_path']}  <=  {rec['full_path']}  ({rec['count']} 箇所)"
                )

            with open(info_path, "w", encoding="utf-8-sig", newline="\r\n") as f:
                f.write("\n".join(lines) + "\n")
        except OSError:
            pass

    def _parse_backup_info(self, bk_dir: str) -> dict:
        parsed = {
            "created_at": "",
            "memo": "",
            "search_root": "",
            "count_text": "",
            "entries": [],
        }
        manifest_path = os.path.join(bk_dir, "backup_manifest.json")
        if os.path.isfile(manifest_path):
            try:
                with open(manifest_path, "r", encoding="utf-8") as jf:
                    m_data = json.load(jf)
                if isinstance(m_data, dict):
                    parsed["created_at"] = str(m_data.get("created_at", ""))
                    parsed["memo"] = str(m_data.get("memo", ""))
                    parsed["search_root"] = str(m_data.get("search_root", ""))
                    raw_entries = m_data.get("entries", [])
                    if isinstance(raw_entries, list):
                        parsed["count_text"] = f"{len(raw_entries)} 件"
                        for ent in raw_entries:
                            if isinstance(ent, dict):
                                rel_p = str(ent.get("rel_path", ""))
                                orig_p = str(ent.get("full_path", ""))
                                if rel_p and orig_p:
                                    parsed["entries"].append((rel_p, orig_p))
                        return parsed
            except Exception:
                pass

        info_path = os.path.join(bk_dir, "backup_info.txt")
        if not os.path.isfile(info_path):
            return parsed
        try:
            with open(info_path, "r", encoding="utf-8-sig") as f:
                text = f.read()
        except OSError:
            return parsed

        for line in text.splitlines():
            if line.startswith("作成日時:"):
                parsed["created_at"] = line.split(":", 1)[1].strip()
            elif line.startswith("メモ:"):
                val = line.split(":", 1)[1].strip()
                if val and val != "(なし)":
                    parsed["memo"] = val
            elif line.startswith("検索対象フォルダ:"):
                val = line.split(":", 1)[1].strip()
                if val and val != "(未指定)":
                    parsed["search_root"] = val
            elif line.startswith("バックアップ済みファイル数:"):
                parsed["count_text"] = line.split(":", 1)[1].strip()
            elif "<=" in line and line.strip().startswith("- "):
                body = line.strip()[2:]
                left_part, right_part = body.split("<=", 1)
                rel_p = left_part.strip()
                orig_p = re.sub(r"\s*\(\d+\s*箇所\)\s*$", "", right_part).strip()
                if rel_p and orig_p:
                    parsed["entries"].append((rel_p, orig_p))
        return parsed

    def _collect_backup_restore_entries(self, bk_dir: str) -> list[tuple[str, str]]:
        info = self._parse_backup_info(bk_dir)
        pairs: list[tuple[str, str]] = []
        seen_src: set[str] = set()

        for rel_p, orig_p in info["entries"]:
            src_file = os.path.join(bk_dir, os.path.normpath(rel_p))
            if os.path.isfile(src_file):
                pairs.append((src_file, os.path.normpath(orig_p)))
                seen_src.add(os.path.normcase(os.path.abspath(src_file)))

        search_root = info["search_root"] or self.dir_var.get().strip()
        ignored_meta = {
            os.path.normcase(os.path.join(bk_dir, "backup_info.txt")),
            os.path.normcase(os.path.join(bk_dir, "backup_manifest.json")),
        }
        for r_path, _, f_names in os.walk(bk_dir):
            for fn in f_names:
                src_file = os.path.join(r_path, fn)
                norm_src = os.path.normcase(os.path.abspath(src_file))
                if norm_src in ignored_meta or norm_src in seen_src:
                    continue
                rel = os.path.relpath(src_file, bk_dir)
                if search_root:
                    dest_guess = os.path.join(os.path.normpath(search_root), rel)
                    pairs.append((src_file, os.path.normpath(dest_guess)))
        return pairs

    def _sync_restored_targets_in_list(self, restored_dest_paths: list[str]):
        if not restored_dest_paths or not hasattr(self, "item_data"):
            return
        restored_norm_map = {
            os.path.normcase(os.path.abspath(p)): os.path.abspath(p)
            for p in restored_dest_paths
        }
        for item_id, info in self.item_data.items():
            full_p = info.get("full_path", "")
            norm_p = os.path.normcase(os.path.abspath(full_p)) if full_p else ""
            if norm_p in restored_norm_map:
                target_p = restored_norm_map[norm_p]
                try:
                    if os.path.isfile(target_p):
                        st = os.stat(target_p)
                        info["file_meta"] = {"mtime_ns": st.st_mtime_ns, "size": st.st_size}
                    vals = list(self.tree.item(item_id, "values"))
                    if len(vals) >= 1:
                        vals[0] = "復元済"
                        self.tree.item(item_id, values=vals)
                except (OSError, tk.TclError):
                    pass

    def open_backup_restore_dialog(self):
        if self.is_running:
            ModernDialog.show_warning(
                self.root, "確認", "処理の実行中は復元を実行できません。"
            )
            return

        base_backup = self._get_backup_root_dir()
        if not os.path.isdir(base_backup):
            ModernDialog.show_info(
                self.root, "バックアップなし", f"バックアップフォルダが見つかりません:\n{base_backup}"
            )
            return

        generations: list[str] = []
        try:
            for d in os.listdir(base_backup):
                if self._is_backup_managed_folder_name(d):
                    full_d = os.path.join(base_backup, d)
                    if os.path.isdir(full_d):
                        generations.append(full_d)
        except OSError as exc:
            ModernDialog.show_error(
                self.root, "読込エラー", f"バックアップ一覧を取得できませんでした:\n{exc}"
            )
            return

        generations.sort(key=lambda p: (os.path.getmtime(p), os.path.basename(p)), reverse=True)

        if not generations:
            ModernDialog.show_info(
                self.root,
                "バックアップなし",
                f"復元可能なバックアップ（{_BACKUP_FOLDER_PREFIX}*）がありません。",
            )
            return

        dlg = tk.Toplevel(self.root)
        dlg.title("バックアップから復元")
        dlg.geometry("720x500")
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=14)
        frame.pack(fill=tk.BOTH, expand=True)

        tk.Label(
            frame,
            text=f"復元するバックアップ世代を選択（保存先: {base_backup}）",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 6))

        lb = tk.Listbox(
            frame,
            font=("Meiryo UI", 9),
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            selectbackground="#eff6ff",
            selectforeground=self.ACCENT_BLUE,
            exportselection=False,
            relief=tk.SOLID,
            bd=1,
            height=5,
        )
        lb.pack(fill=tk.X, pady=(0, 8))

        for g_path in generations:
            g_name = os.path.basename(g_path)
            meta = self._parse_backup_info(g_path)
            dt_str = meta["created_at"] or datetime.datetime.fromtimestamp(
                os.path.getmtime(g_path)
            ).strftime("%Y-%m-%d %H:%M:%S")
            cnt_str = meta["count_text"] or "件数不明"
            memo_part = f"   |   メモ: {meta['memo']}" if meta["memo"] else ""
            lb.insert(tk.END, f"{g_name}   |   {dt_str}   |   {cnt_str}{memo_part}")

        tk.Label(
            frame,
            text="復元するファイルを選択（複数選択可・未選択の場合は世代内すべて対象）",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=("Meiryo UI", 8),
        ).pack(anchor="w", pady=(0, 2))

        file_lb = tk.Listbox(
            frame,
            font=("Consolas", 9),
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            selectbackground="#eff6ff",
            selectforeground=self.ACCENT_BLUE,
            selectmode=tk.EXTENDED,
            exportselection=False,
            relief=tk.SOLID,
            bd=1,
            height=7,
        )
        file_lb.pack(fill=tk.BOTH, expand=True, pady=(0, 12))

        current_pairs: list[tuple[str, str]] = []
        selected_gen_idx: int | None = 0 if generations else None

        def get_active_gen_index() -> int | None:
            nonlocal selected_gen_idx
            sel = lb.curselection()
            if sel and 0 <= sel[0] < len(generations):
                selected_gen_idx = int(sel[0])
                return selected_gen_idx
            if selected_gen_idx is not None and 0 <= selected_gen_idx < len(generations):
                return selected_gen_idx
            return None

        def refresh_detail(_e=None):
            nonlocal current_pairs, selected_gen_idx
            file_lb.delete(0, tk.END)
            current_pairs = []
            sel = lb.curselection()
            if sel and 0 <= sel[0] < len(generations):
                selected_gen_idx = int(sel[0])
            idx = selected_gen_idx
            if idx is None or not (0 <= idx < len(generations)):
                return
            g_path = generations[idx]
            current_pairs = self._collect_backup_restore_entries(g_path)
            for _, dest_p in current_pairs:
                file_lb.insert(tk.END, dest_p)
            if current_pairs:
                file_lb.selection_set(0, tk.END)

        def on_gen_click(event):
            lb.focus_set()
            clicked_idx = lb.nearest(event.y)
            if 0 <= clicked_idx < len(generations):
                lb.selection_clear(0, tk.END)
                lb.selection_set(clicked_idx)
                lb.activate(clicked_idx)
                refresh_detail()

        lb.bind("<<ListboxSelect>>", refresh_detail)
        lb.bind("<ButtonRelease-1>", on_gen_click)
        lb.selection_set(0)
        lb.activate(0)
        refresh_detail()

        def do_restore():
            idx = get_active_gen_index()
            if idx is None or not (0 <= idx < len(generations)):
                ModernDialog.show_warning(dlg, "確認", "復元するバックアップ世代を選択してください。")
                return
            g_path = generations[idx]
            picked_indices = list(file_lb.curselection())
            if picked_indices:
                pairs = [current_pairs[i] for i in picked_indices if 0 <= i < len(current_pairs)]
            else:
                pairs = list(current_pairs)

            if not pairs:
                ModernDialog.show_warning(
                    dlg, "確認", "このバックアップ世代から復元できるファイルが見つかりません。"
                )
                return

            if not ModernDialog.ask_yes_no(
                dlg,
                "復元の実行確認",
                f"バックアップ世代「{os.path.basename(g_path)}」から\n"
                f"{len(pairs)} 件のファイルを元の場所へ上書き復元しますか？",
                confirm_text="復元実行",
                cancel_text="キャンセル",
                variant="primary",
            ):
                return

            restored_cnt = 0
            restored_paths: list[str] = []
            failed_list: list[str] = []
            for src_file, dest_file in pairs:
                try:
                    parent_dir = os.path.dirname(dest_file)
                    if parent_dir:
                        os.makedirs(parent_dir, exist_ok=True)
                    shutil.copy2(src_file, dest_file)
                    restored_cnt += 1
                    restored_paths.append(dest_file)
                except OSError as exc:
                    failed_list.append(f"{dest_file}: {exc}")

            self._sync_restored_targets_in_list(restored_paths)
            dlg.destroy()

            if failed_list:
                ModernDialog.show_warning(
                    self.root,
                    "復元完了（一部エラー）",
                    f"復元完了: {restored_cnt} 件 / 失敗: {len(failed_list)} 件\n\n"
                    + "\n".join(failed_list[:8]),
                )
            else:
                self.status_msg_var.set(f"バックアップから {restored_cnt} 件を復元しました")
                ModernDialog.show_success(
                    self.root,
                    "復元完了",
                    f"バックアップから {restored_cnt} 件のファイルを元の場所へ復元しました。",
                )

        btn_row = tk.Frame(frame, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X)

        RoundedButton(
            btn_row,
            text="閉じる",
            command=dlg.destroy,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=80,
            height=28,
            radius=7,
        ).pack(side=tk.RIGHT)

        RoundedButton(
            btn_row,
            text="選択ファイルを復元",
            command=do_restore,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=136,
            height=28,
            radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT, padx=(0, 6))

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")

    def open_backup_folder(self):
        base_backup = self._get_backup_root_dir()
        try:
            os.makedirs(base_backup, exist_ok=True)
            if hasattr(os, "startfile"):
                os.startfile(base_backup)
            elif sys.platform == "darwin":
                subprocess.Popen(["open", base_backup])
            else:
                subprocess.Popen(["xdg-open", base_backup])
        except OSError as exc:
            user_bk = get_user_backup_dir()
            if os.path.normcase(os.path.abspath(base_backup)) != os.path.normcase(
                os.path.abspath(user_bk)
            ):
                if ModernDialog.ask_yes_no(
                    self.root,
                    "バックアップフォルダ作成エラー",
                    f"バックアップフォルダを開けませんでした（{exc}）。\n\n"
                    f"ユーザー領域のバックアップフォルダを作成して開きますか？\n{user_bk}",
                    confirm_text="ユーザー領域で開く",
                    cancel_text="閉じる",
                ):
                    try:
                        os.makedirs(user_bk, exist_ok=True)
                        self.backup_dir_path = user_bk
                        if hasattr(os, "startfile"):
                            os.startfile(user_bk)
                        elif sys.platform == "darwin":
                            subprocess.Popen(["open", user_bk])
                        else:
                            subprocess.Popen(["xdg-open", user_bk])
                        return
                    except Exception as exc2:
                        ModernDialog.show_error(
                            self.root, "エラー", f"バックアップフォルダを開けませんでした:\n{exc2}"
                        )
                        return
            ModernDialog.show_error(
                self.root, "エラー", f"バックアップフォルダを開けませんでした:\n{exc}"
            )
        except Exception as exc:
            ModernDialog.show_error(
                self.root, "エラー", f"バックアップフォルダを開けませんでした:\n{exc}"
            )

    def new_process(self):
        if self.is_running:
            ModernDialog.show_warning(
                self.root, "確認", "処理の実行中は新規作業に切り替えられません。"
            )
            return

        has_input = bool(
            self.dir_var.get().strip()
            or self.before_text.get("1.0", "end-1c")
            or self.after_text.get("1.0", "end-1c")
            or self.tree.get_children()
        )
        if has_input:
            if not ModernDialog.ask_yes_no(
                self.root,
                "新規作業の確認",
                "現在の検索条件・文字列・抽出ファイル一覧をすべてクリアして、新しい作業を開始しますか？",
                confirm_text="クリアする",
                cancel_text="キャンセル",
            ):
                return

        self.dir_var.set("")
        self.before_text.delete("1.0", tk.END)
        self.after_text.delete("1.0", tk.END)
        self.clear_file_list()
        self._save_all_ui_state_now()
        self._refresh_undo_redo_buttons()
        self._apply_text_decorations_all()
        self.status_msg_var.set("新規作業用に項目をクリアしました")

    def save_log(self):
        filepath = filedialog.asksaveasfilename(
            title="作業ログを書き出す",
            defaultextension=".txt",
            filetypes=[
                ("テキストファイル (*.txt)", "*.txt"),
                ("CSVファイル (*.csv)", "*.csv"),
                ("すべてのファイル (*.*)", "*.*"),
            ],
        )
        if not filepath:
            return

        search_str = self.before_text.get("1.0", "end-1c")
        replace_str = self.after_text.get("1.0", "end-1c")
        now_str = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")

        try:
            if filepath.lower().endswith(".csv"):
                with open(filepath, "w", encoding="utf-8-sig", newline="") as f:
                    writer = csv.writer(f)
                    writer.writerow(["出力日時", now_str])
                    writer.writerow(["対象フォルダ", self.dir_var.get()])
                    writer.writerow(["ファイル名フィルタ", self.filter_var.get()])
                    writer.writerow(["除外パターン", self.exclude_var.get()])
                    writer.writerow(["日付保持設定", self._get_date_mode_summary()])
                    writer.writerow(["検索するテキスト", search_str])
                    writer.writerow(["置き換えるテキスト", replace_str])
                    writer.writerow([])
                    writer.writerow(
                        ["対象", "状態", "ファイル名", "パス", "個数", "文字コード", "改行コード"]
                    )
                    for item_id in self.tree.get_children():
                        checked_mark = "対象" if self.item_data[item_id]["checked"] else "除外"
                        vals = self.tree.item(item_id, "values")
                        writer.writerow([checked_mark, *vals])
            else:
                with open(filepath, "w", encoding="utf-8-sig", newline="\r\n") as f:
                    f.write("=== MultiTextReplacer 作業ログ ===\n")
                    f.write(f"出力日時: {now_str}\n")
                    f.write(f"対象フォルダ: {self.dir_var.get()}\n")
                    f.write(f"サブフォルダ検索: {'有効' if self.sub_var.get() else '無効'}\n")
                    f.write(f"ファイル名フィルタ: {self.filter_var.get()}\n")
                    f.write(f"除外パターン: {self.exclude_var.get()}\n")
                    f.write(f"読み込み文字コード: {self.encoding_var.get()}\n")
                    f.write(f"保存時の改行コード: {self.newline_var.get()}\n")
                    f.write(f"{self._get_date_mode_summary()}\n\n")

                    f.write("--- [検索するテキスト] ---\n")
                    f.write(search_str + "\n\n")

                    f.write("--- [置き換えるテキスト] ---\n")
                    f.write(replace_str + "\n\n")

                    f.write(
                        f"--- [抽出ファイル一覧 ({len(self.tree.get_children())}件)] ---\n"
                    )
                    f.write("対象\t状態\tファイル名\tパス\t個数\t文字コード\t改行コード\n")
                    for item_id in self.tree.get_children():
                        checked_mark = "[x]" if self.item_data[item_id]["checked"] else "[ ]"
                        vals = self.tree.item(item_id, "values")
                        f.write(
                            f"{checked_mark}\t{vals[0]}\t{vals[1]}\t{vals[2]}\t{vals[3]}\t{vals[4]}\t{vals[5]}\n"
                        )

            self.status_msg_var.set(f"作業ログを保存しました: {filepath}")
            ModernDialog.show_success(
                self.root, "ログ保存完了", f"作業ログファイルを保存しました。\n\n保存先:\n{filepath}"
            )
        except OSError as exc:
            ModernDialog.show_error(
                self.root, "保存エラー", f"ログファイルの保存に失敗しました:\n{exc}"
            )

    def open_exec_option_dialog(self):
        dlg = tk.Toplevel(self.root)
        dlg.title("設定 - MultiTextReplacer")
        dlg.geometry("640x880")
        dlg.resizable(True, True)
        dlg.minsize(560, 520)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        dlg.grab_set()
        apply_titlebar_color(dlg, self.BG_CARD)

        font_norm = ("Meiryo UI", 9)
        font_note = ("Meiryo UI", 8)

        dlg_save_texts_var = tk.BooleanVar(value=self.auto_save_texts_var.get())
        dlg_save_layout_var = tk.BooleanVar(value=self.auto_save_layout_var.get())
        dlg_hist_limit_var = tk.StringVar(value=str(self.history_limit))
        dlg_storage_fmt_var = tk.StringVar(
            value=self._storage_label_for_format(self.storage_format)
        )
        dlg_custom_path_var = tk.StringVar(value=self.custom_storage_path)

        init_dates_on = bool(
            self.preserve_dates_var.get()
            and (
                self.preserve_mtime_var.get()
                or self.preserve_ctime_var.get()
                or self.preserve_atime_var.get()
            )
        )
        dlg_all_dates_var = tk.BooleanVar(value=init_dates_on)
        dlg_mtime_var = tk.BooleanVar(value=self.preserve_mtime_var.get() if init_dates_on else False)
        dlg_ctime_var = tk.BooleanVar(value=self.preserve_ctime_var.get() if init_dates_on else False)
        dlg_atime_var = tk.BooleanVar(value=self.preserve_atime_var.get() if init_dates_on else False)

        dlg_beginner_var = tk.BooleanVar(value=self.beginner_mode)
        dlg_preview_var = tk.BooleanVar(value=self.preview_before_replace)
        dlg_confirm_search_var = tk.BooleanVar(value=self.confirm_search)
        dlg_confirm_replace_var = tk.BooleanVar(value=self.confirm_replace)
        dlg_sync_scroll_var = tk.BooleanVar(value=self.sync_text_scroll)
        dlg_zero_mode_var = tk.StringVar(value=self.zero_row_mode)

        dlg_regex_enabled_var = tk.BooleanVar(value=self.regex_enabled)
        dlg_regex_mode_var = tk.StringVar(value=regex_key_to_label(self.regex_mode))
        dlg_regex_multiline_var = tk.BooleanVar(value=self.regex_multiline)
        dlg_regex_dotall_var = tk.BooleanVar(value=self.regex_dotall)
        dlg_regex_ignorecase_var = tk.BooleanVar(value=self.regex_ignorecase)

        lang_keys = list(self.active_syntax_specs.keys())
        dlg_syntax_enabled_var = tk.BooleanVar(value=self.syntax_highlight_enabled)
        dlg_syntax_lang_var = tk.StringVar(
            value=(
                self.syntax_language
                if self.syntax_language in lang_keys
                else (lang_keys[0] if lang_keys else self.DEFAULT_SYNTAX_LANG)
            )
        )
        dlg_syntax_ext_var = tk.StringVar(value=self.syntax_ext_file_path)
        dlg_special_glyph_var = tk.BooleanVar(value=self.special_glyph_enabled)
        dlg_entity_convert_var = tk.BooleanVar(value=self.entity_convert_enabled)
        dlg_font_size_var = tk.StringVar(value=str(self.editor_font_size))

        dlg_backup_var = tk.BooleanVar(value=self.backup_enabled)
        dlg_backup_dir_var = tk.StringVar(value=self.backup_dir_path)
        dlg_backup_gens_var = tk.StringVar(value=str(self.backup_max_gens))

        enabled_var = tk.BooleanVar(value=self.exec_option_enabled)
        exe_var = tk.StringVar(value=self.exec_program_path)
        args_var = tk.StringVar(value=self.exec_extra_args)
        preview_var = tk.StringVar()

        bottom_bar = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=10)
        bottom_bar.pack(side=tk.BOTTOM, fill=tk.X)
        tk.Frame(dlg, height=1, bg=self.BORDER_SOFT).pack(side=tk.BOTTOM, fill=tk.X)

        scroll_canvas = tk.Canvas(dlg, bg=self.BG_CARD, highlightthickness=0, bd=0)
        v_scroll = ModernScrollbar(
            dlg,
            orient=tk.VERTICAL,
            command=scroll_canvas.yview,
            bg_track=self.BG_CARD,
            thickness=10,
        )
        scroll_canvas.configure(yscrollcommand=v_scroll.set)
        v_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        scroll_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        frame = tk.Frame(scroll_canvas, bg=self.BG_CARD, padx=18, pady=12)
        win_id = scroll_canvas.create_window(0, 0, window=frame, anchor="nw")

        def _on_frame_cfg(_e):
            if scroll_canvas.winfo_exists():
                scroll_canvas.configure(scrollregion=scroll_canvas.bbox("all"))

        def _on_canvas_cfg(e):
            if scroll_canvas.winfo_exists():
                scroll_canvas.itemconfigure(win_id, width=max(1, e.width))

        frame.bind("<Configure>", _on_frame_cfg)
        scroll_canvas.bind("<Configure>", _on_canvas_cfg)

        def _on_wheel(e):
            if not dlg.winfo_exists() or not scroll_canvas.winfo_exists():
                return
            try:
                x_root, y_root = dlg.winfo_pointerxy()
                dx1, dy1 = dlg.winfo_rootx(), dlg.winfo_rooty()
                dx2, dy2 = dx1 + dlg.winfo_width(), dy1 + dlg.winfo_height()
                if dx1 <= x_root <= dx2 and dy1 <= y_root <= dy2:
                    scroll_canvas.yview_scroll(int(-1 * (e.delta / 120)), "units")
                    return "break"
            except tk.TclError:
                pass
            return None

        wheel_funcid = dlg.bind_all("<MouseWheel>", _on_wheel, add="+")

        def _cleanup_wheel(_e):
            try:
                if wheel_funcid:
                    dlg.unbind_all("<MouseWheel>")
            except tk.TclError:
                pass

        dlg.bind("<Destroy>", _cleanup_wheel, add="+")

        def update_preview(*_):
            exe_raw = exe_var.get().strip()
            if not enabled_var.get() or not exe_raw:
                preview_var.set("(既定の関連付けアプリケーションで開きます)")
            else:
                cmd_list, parse_err = self._build_editor_command(
                    exe_raw, args_var.get(), "<対象ファイルパス>"
                )
                joined = " ".join(
                    f'"{part}"' if (" " in part or not part) else part for part in cmd_list
                )
                if parse_err:
                    preview_var.set(f"{joined}  [※引数解釈注意]")
                else:
                    preview_var.set(joined)

        def is_auto_save_active() -> bool:
            return bool(dlg_save_texts_var.get() or dlg_save_layout_var.get())

        def browse_storage_file():
            if not is_auto_save_active():
                return
            fmt_now = self._normalize_storage_format(dlg_storage_fmt_var.get())
            ext = "json" if fmt_now == "json" else "db"
            desc = "JSONファイル (*.json)" if ext == "json" else "SQLiteデータベース (*.db)"
            selected = filedialog.asksaveasfilename(
                parent=dlg,
                title="設定ファイルの保存先を選択",
                initialdir=self.default_settings_dir,
                initialfile=f"{_CONFIG_BASENAME}.{ext}",
                defaultextension=f".{ext}",
                filetypes=[(desc, f"*.{ext}"), ("すべてのファイル (*.*)", "*.*")],
            )
            if selected:
                dlg_custom_path_var.set(os.path.normpath(selected))

        def browse_syntax_ext():
            if not dlg_syntax_enabled_var.get():
                return
            selected = filedialog.askopenfilename(
                parent=dlg,
                title="外部シンタックス定義ファイルを選択",
                initialdir=self.default_settings_dir,
                filetypes=[("JSONファイル (*.json)", "*.json"), ("すべてのファイル (*.*)", "*.*")],
            )
            if selected:
                dlg_syntax_ext_var.set(os.path.normpath(selected))
                merged, err = load_merged_syntax_specs(dlg_syntax_ext_var.get())
                if err:
                    ModernDialog.show_warning(dlg, "定義読み込み警告", err)
                else:
                    new_keys = list(merged.keys())
                    lang_select.set_values(new_keys)
                    if dlg_syntax_lang_var.get() not in new_keys and new_keys:
                        dlg_syntax_lang_var.set(new_keys[0])

        def browse_exe():
            selected = filedialog.askopenfilename(
                parent=dlg,
                title="外部エディタ・実行ファイルを選択",
                filetypes=[("実行ファイル (*.exe)", "*.exe"), ("すべてのファイル (*.*)", "*.*")],
            )
            if selected:
                exe_var.set(os.path.normpath(selected))

        def browse_backup_dir():
            selected = filedialog.askdirectory(parent=dlg, title="バックアップ保存先フォルダを選択")
            if selected:
                dlg_backup_dir_var.set(os.path.normpath(selected))

        def prompt_backup_dir_if_empty() -> bool:
            if not dlg_backup_var.get() or dlg_backup_dir_var.get().strip():
                return True
            default_bk = (
                get_user_backup_dir()
                if self.uses_user_settings_dir
                else os.path.join(self.app_base_dir, "backups")
            )
            choose_dir = ModernDialog.ask_yes_no(
                dlg,
                "バックアップフォルダの指定",
                "バックアップが有効ですが、保存先フォルダが指定されていません。\n"
                "バックアップ先フォルダを指定しますか？\n\n"
                f"※ 指定しない場合は既定フォルダ（{default_bk}）を使用します。",
                confirm_text="フォルダを指定",
                cancel_text="既定のまま続行",
            )
            if choose_dir:
                selected_bk = filedialog.askdirectory(
                    parent=dlg, title="バックアップ保存先フォルダを選択"
                )
                if not selected_bk:
                    return False
                dlg_backup_dir_var.set(os.path.normpath(selected_bk))
            return True
        tk.Label(
            frame,
            text="正規表現検索・置換設定",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 3))

        regex_mode_row = tk.Frame(frame, bg=self.BG_CARD)
        lbl_reg_mode = tk.Label(
            regex_mode_row, text="適用対象:", bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note
        )
        regex_mode_select = ModernSelectBox(
            regex_mode_row,
            variable=dlg_regex_mode_var,
            values=REGEX_MODE_OPTIONS,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=28,
            font=font_norm,
            enabled=dlg_regex_enabled_var.get(),
        )

        chk_reg_m = ModernCheckbutton(
            frame,
            text="複数行に対応 (MULTILINE)",
            variable=dlg_regex_multiline_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
            enabled=dlg_regex_enabled_var.get(),
        )

        chk_reg_s = ModernCheckbutton(
            frame,
            text="「.」を改行にも一致させる (DOTALL)",
            variable=dlg_regex_dotall_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
            enabled=dlg_regex_enabled_var.get(),
        )

        chk_reg_i = ModernCheckbutton(
            frame,
            text="大文字・小文字を無視する (IGNORECASE)",
            variable=dlg_regex_ignorecase_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
            enabled=dlg_regex_enabled_var.get(),
        )

        def sync_regex_controls():
            is_on = dlg_regex_enabled_var.get()
            lbl_reg_mode.config(fg=self.TEXT_SUB if is_on else "#94a3b8")
            regex_mode_select.set_enabled(is_on)
            chk_reg_m.set_enabled(is_on)
            chk_reg_s.set_enabled(is_on)
            chk_reg_i.set_enabled(is_on)

        ModernCheckbutton(
            frame,
            text="正規表現を有効にする",
            variable=dlg_regex_enabled_var,
            bg_outer=self.BG_CARD,
            command=sync_regex_controls,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))

        regex_mode_row.pack(fill=tk.X, padx=(18, 0), pady=(1, 3))
        lbl_reg_mode.pack(side=tk.LEFT, padx=(0, 6))
        regex_mode_select.pack(side=tk.LEFT, fill=tk.X, expand=True)

        chk_reg_m.pack(fill=tk.X, padx=(18, 0), pady=(1, 1))
        chk_reg_s.pack(fill=tk.X, padx=(18, 0), pady=(1, 1))
        chk_reg_i.pack(fill=tk.X, padx=(18, 0), pady=(1, 6))
        sync_regex_controls()

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(2, 6))

        tk.Label(
            frame,
            text="ビギナーサポート(初心者向けの表示)",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 3))

        ModernCheckbutton(
            frame,
            text="ビギナーモードを有効にする（ヘルプバッジを表示）",
            variable=dlg_beginner_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 6))

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(2, 6))

        tk.Label(
            frame,
            text="自動保存・設定ファイル保存先",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 3))

        opt_sub_row = tk.Frame(frame, bg=self.BG_CARD)
        lbl_fmt = tk.Label(
            opt_sub_row, text="保存形式:", bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note
        )
        storage_fmt_select = ModernSelectBox(
            opt_sub_row,
            variable=dlg_storage_fmt_var,
            values=self.STORAGE_FORMAT_OPTIONS,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=28,
            font=font_norm,
            enabled=is_auto_save_active(),
        )
        lbl_hist = tk.Label(
            opt_sub_row, text="履歴保存件数:", bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note
        )
        hist_field = RoundedField(
            opt_sub_row,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            radius=7,
            height=28,
            pad_x=6,
            pad_y=2,
        )
        hist_entry = tk.Entry(
            hist_field.inner,
            textvariable=dlg_hist_limit_var,
            width=6,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
        )
        hist_entry.pack(fill=tk.BOTH, expand=True)
        hist_entry.bind("<FocusIn>", lambda _e: hist_field.set_focus(True))
        hist_entry.bind("<FocusOut>", lambda _e: hist_field.set_focus(False))

        lbl_storage_path = tk.Label(
            frame,
            text="保存先指定（任意）:",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        )
        db_row = tk.Frame(frame, bg=self.BG_CARD)
        db_field = RoundedField(
            db_row, bg_outer=self.BG_CARD, bg_field=self.BG_SURFACE, radius=7, height=26
        )
        db_field.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 6))
        db_entry = tk.Entry(
            db_field.inner,
            textvariable=dlg_custom_path_var,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
        )
        db_entry.pack(fill=tk.BOTH, expand=True)
        db_entry.bind("<FocusIn>", lambda _e: db_field.set_focus(True))
        db_entry.bind("<FocusOut>", lambda _e: db_field.set_focus(False))

        btn_browse_storage = RoundedButton(
            db_row,
            text="参照...",
            command=browse_storage_file,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=76,
            height=26,
            radius=7,
        )
        btn_browse_storage.pack(side=tk.LEFT)

        def sync_storage_controls():
            is_on = is_auto_save_active()
            st = tk.NORMAL if is_on else tk.DISABLED
            fg_c = self.TEXT_SUB if is_on else "#94a3b8"
            bg_c = self.BG_SURFACE if is_on else "#f1f5f9"
            lbl_fmt.config(fg=fg_c)
            lbl_hist.config(fg=fg_c)
            lbl_storage_path.config(fg=fg_c)
            storage_fmt_select.set_enabled(is_on)
            hist_entry.config(state=st, fg=self.TEXT_MAIN if is_on else "#94a3b8", bg=bg_c)
            hist_field.set_focus(False)
            hist_field.set_field_bg(bg_c)
            db_entry.config(state=st, fg=self.TEXT_MAIN if is_on else "#94a3b8", bg=bg_c)
            db_field.set_focus(False)
            db_field.set_field_bg(bg_c)
            btn_browse_storage.set_state(st)

        ModernCheckbutton(
            frame,
            text="置換テキストの自動保存",
            variable=dlg_save_texts_var,
            bg_outer=self.BG_CARD,
            command=sync_storage_controls,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))

        ModernCheckbutton(
            frame,
            text="画面レイアウト・検索条件・履歴の自動保存",
            variable=dlg_save_layout_var,
            bg_outer=self.BG_CARD,
            command=sync_storage_controls,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 4))

        opt_sub_row.pack(fill=tk.X, pady=(0, 2))
        lbl_fmt.pack(side=tk.LEFT, padx=(0, 4))
        storage_fmt_select.pack(side=tk.LEFT, padx=(0, 14))
        lbl_hist.pack(side=tk.LEFT, padx=(0, 4))
        hist_field.pack(side=tk.LEFT)
        lbl_storage_path.pack(anchor="w")
        db_row.pack(fill=tk.X, pady=(2, 6))
        sync_storage_controls()

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(2, 6))

        tk.Label(
            frame,
            text="プレビュー・表示・シンタックスハイライト・文字サイズ",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 3))

        ModernCheckbutton(
            frame,
            text="一括置換の前に「置換前プレビュー」画面を表示する",
            variable=dlg_preview_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))

        ModernCheckbutton(
            frame,
            text="検索実行前に確認ダイアログを表示する",
            variable=dlg_confirm_search_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))

        ModernCheckbutton(
            frame,
            text="一括置換実行前に確認ダイアログを表示する",
            variable=dlg_confirm_replace_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))

        ModernCheckbutton(
            frame,
            text="検索するテキストと置き換えるテキストのスクロールを連動する",
            variable=dlg_sync_scroll_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))

        ModernCheckbutton(
            frame,
            text="絵文字・特殊文字のグラフィカル強調を表示する",
            variable=dlg_special_glyph_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))

        ModernCheckbutton(
            frame,
            text="特殊文字・機種依存文字を数値文字参照に変換する機能を有効化（実験的機能・要注意）",
            variable=dlg_entity_convert_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 4))

        font_size_row = tk.Frame(frame, bg=self.BG_CARD)
        font_size_row.pack(fill=tk.X, pady=(0, 4))
        tk.Label(
            font_size_row,
            text="テキスト欄の文字サイズ (8〜24 pt):",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        ).pack(side=tk.LEFT, padx=(0, 6))
        fs_field = RoundedField(
            font_size_row,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            radius=7,
            height=26,
            pad_x=6,
            pad_y=2,
        )
        fs_field.pack(side=tk.LEFT)
        fs_entry = tk.Entry(
            fs_field.inner,
            textvariable=dlg_font_size_var,
            width=6,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
        )
        fs_entry.pack(fill=tk.BOTH, expand=True)
        fs_entry.bind("<FocusIn>", lambda _e: fs_field.set_focus(True))
        fs_entry.bind("<FocusOut>", lambda _e: fs_field.set_focus(False))

        syntax_row = tk.Frame(frame, bg=self.BG_CARD)
        syntax_row.pack(fill=tk.X, pady=(0, 2))
        lbl_syn_lang = tk.Label(
            syntax_row, text="言語:", bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note
        )
        lang_select = ModernSelectBox(
            syntax_row,
            variable=dlg_syntax_lang_var,
            values=lang_keys,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=26,
            font=font_norm,
            enabled=dlg_syntax_enabled_var.get(),
        )

        lbl_syn_ext = tk.Label(
            frame,
            text="外部シンタックス定義ファイルの読込（JSON形式）:",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        )
        syn_ext_row = tk.Frame(frame, bg=self.BG_CARD)
        syn_ext_field = RoundedField(
            syn_ext_row, bg_outer=self.BG_CARD, bg_field=self.BG_SURFACE, radius=7, height=26
        )
        syn_ext_field.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 6))
        syn_ext_entry = tk.Entry(
            syn_ext_field.inner,
            textvariable=dlg_syntax_ext_var,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
        )
        syn_ext_entry.pack(fill=tk.BOTH, expand=True)
        syn_ext_entry.bind("<FocusIn>", lambda _e: syn_ext_field.set_focus(True))
        syn_ext_entry.bind("<FocusOut>", lambda _e: syn_ext_field.set_focus(False))
        btn_browse_syn_ext = RoundedButton(
            syn_ext_row,
            text="読込...",
            command=browse_syntax_ext,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=76,
            height=26,
            radius=7,
        )
        btn_browse_syn_ext.pack(side=tk.LEFT)

        lbl_syn_note = tk.Label(
            frame,
            text="※ 外部シンタックス定義ファイルの読込・言語設定は「OK」ボタンを押すまで反映されません。",
            bg=self.BG_CARD,
            fg="#b45309",
            font=font_note,
        )

        def sync_syntax_controls():
            is_on = dlg_syntax_enabled_var.get()
            st = tk.NORMAL if is_on else tk.DISABLED
            fg_c = self.TEXT_SUB if is_on else "#94a3b8"
            bg_c = self.BG_SURFACE if is_on else "#f1f5f9"
            lbl_syn_lang.config(fg=fg_c)
            lbl_syn_ext.config(fg=fg_c)
            lbl_syn_note.config(fg="#b45309" if is_on else "#94a3b8")
            lang_select.set_enabled(is_on)
            syn_ext_entry.config(
                state=st, fg=self.TEXT_MAIN if is_on else "#94a3b8", bg=bg_c
            )
            syn_ext_field.set_focus(False)
            syn_ext_field.set_field_bg(bg_c)
            btn_browse_syn_ext.set_state(st)

        ModernCheckbutton(
            syntax_row,
            text="シンタックスハイライトを有効にする",
            variable=dlg_syntax_enabled_var,
            bg_outer=self.BG_CARD,
            command=sync_syntax_controls,
            font=font_norm,
            width=245,
        ).pack(side=tk.LEFT, padx=(0, 8))
        lbl_syn_lang.pack(side=tk.LEFT, padx=(0, 4))
        lang_select.pack(side=tk.LEFT, fill=tk.X, expand=True)

        lbl_syn_ext.pack(anchor="w", pady=(2, 0))
        syn_ext_row.pack(fill=tk.X, pady=(2, 2))
        lbl_syn_note.pack(anchor="w", pady=(0, 6))
        sync_syntax_controls()

        zero_row = tk.Frame(frame, bg=self.BG_CARD)
        zero_row.pack(fill=tk.X, pady=(0, 6))
        tk.Label(
            zero_row,
            text="置換0件ファイルの扱い:",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        ).pack(side=tk.LEFT, padx=(0, 8))
        ModernSelectBox(
            zero_row,
            variable=dlg_zero_mode_var,
            values=self.ZERO_ROW_OPTIONS,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=28,
            font=font_norm,
        ).pack(side=tk.LEFT, fill=tk.X, expand=True)

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(2, 6))

        tk.Label(
            frame,
            text="日付保持設定",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 3))

        date_kinds_row = tk.Frame(frame, bg=self.BG_CARD)
        chk_mtime = ModernCheckbutton(
            date_kinds_row,
            text="更新日時を保持",
            variable=dlg_mtime_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
            enabled=dlg_all_dates_var.get(),
            width=136,
        )
        chk_mtime.pack(side=tk.LEFT, padx=(0, 4))

        chk_ctime = ModernCheckbutton(
            date_kinds_row,
            text="作成日時を保持",
            variable=dlg_ctime_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
            enabled=dlg_all_dates_var.get(),
            width=136,
        )
        chk_ctime.pack(side=tk.LEFT, padx=(0, 4))

        chk_atime = ModernCheckbutton(
            date_kinds_row,
            text="アクセス日時を保持",
            variable=dlg_atime_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
            enabled=dlg_all_dates_var.get(),
            width=156,
        )
        chk_atime.pack(side=tk.LEFT)

        def on_toggle_dlg_all_dates():
            is_on = dlg_all_dates_var.get()
            if is_on:
                if not dlg_mtime_var.get() and not dlg_ctime_var.get() and not dlg_atime_var.get():
                    dlg_mtime_var.set(True)
                    dlg_ctime_var.set(True)
            else:
                dlg_mtime_var.set(False)
                dlg_ctime_var.set(False)
                dlg_atime_var.set(False)
            chk_mtime.set_enabled(is_on)
            chk_ctime.set_enabled(is_on)
            chk_atime.set_enabled(is_on)

        ModernCheckbutton(
            frame,
            text="ファイルの日付を保持する",
            variable=dlg_all_dates_var,
            bg_outer=self.BG_CARD,
            command=on_toggle_dlg_all_dates,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))
        date_kinds_row.pack(fill=tk.X, padx=(18, 0), pady=(1, 6))

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(0, 6))

        tk.Label(
            frame,
            text="置換前バックアップ設定（保存先・世代管理）",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 3))

        lbl_bk_dir = tk.Label(
            frame,
            text="バックアップ先フォルダ:",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        )
        bk_row = tk.Frame(frame, bg=self.BG_CARD)
        bk_field = RoundedField(
            bk_row, bg_outer=self.BG_CARD, bg_field=self.BG_SURFACE, radius=7, height=26
        )
        bk_field.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 6))
        bk_entry = tk.Entry(
            bk_field.inner,
            textvariable=dlg_backup_dir_var,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
        )
        bk_entry.pack(fill=tk.BOTH, expand=True)
        bk_entry.bind("<FocusIn>", lambda _e: bk_field.set_focus(True))
        bk_entry.bind("<FocusOut>", lambda _e: bk_field.set_focus(False))
        btn_bk_browse = RoundedButton(
            bk_row,
            text="参照...",
            command=browse_backup_dir,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=76,
            height=26,
            radius=7,
        )
        btn_bk_browse.pack(side=tk.LEFT)

        bk_gens_row = tk.Frame(frame, bg=self.BG_CARD)
        lbl_bk_gens = tk.Label(
            bk_gens_row,
            text="世代管理（0で無制限）:",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        )
        lbl_bk_gens.pack(side=tk.LEFT, padx=(0, 6))
        bk_gens_field = RoundedField(
            bk_gens_row,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            radius=7,
            height=26,
            pad_x=6,
            pad_y=2,
        )
        bk_gens_field.pack(side=tk.LEFT)
        bk_gens_entry = tk.Entry(
            bk_gens_field.inner,
            textvariable=dlg_backup_gens_var,
            width=6,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
        )
        bk_gens_entry.pack(fill=tk.BOTH, expand=True)
        bk_gens_entry.bind("<FocusIn>", lambda _e: bk_gens_field.set_focus(True))
        bk_gens_entry.bind("<FocusOut>", lambda _e: bk_gens_field.set_focus(False))

        _handling_backup_toggle = False

        def sync_backup_controls(from_toggle: bool = False):
            nonlocal _handling_backup_toggle
            if _handling_backup_toggle:
                return
            is_on = dlg_backup_var.get()
            if from_toggle and is_on:
                _handling_backup_toggle = True
                try:
                    prompt_backup_dir_if_empty()
                finally:
                    _handling_backup_toggle = False
            st = tk.NORMAL if is_on else tk.DISABLED
            fg_c = self.TEXT_SUB if is_on else "#94a3b8"
            bg_c = self.BG_SURFACE if is_on else "#f1f5f9"
            lbl_bk_dir.config(fg=fg_c)
            lbl_bk_gens.config(fg=fg_c)
            bk_entry.config(state=st, fg=self.TEXT_MAIN if is_on else "#94a3b8", bg=bg_c)
            bk_gens_entry.config(state=st, fg=self.TEXT_MAIN if is_on else "#94a3b8", bg=bg_c)
            bk_field.set_focus(False)
            bk_field.set_field_bg(bg_c)
            bk_gens_field.set_focus(False)
            bk_gens_field.set_field_bg(bg_c)
            btn_bk_browse.set_state(st)

        ModernCheckbutton(
            frame,
            text="置換実行前に元ファイルをバックアップする",
            variable=dlg_backup_var,
            bg_outer=self.BG_CARD,
            command=lambda: sync_backup_controls(from_toggle=True),
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))
        lbl_bk_dir.pack(anchor="w")
        bk_row.pack(fill=tk.X, pady=(2, 4))
        bk_gens_row.pack(fill=tk.X, pady=(0, 6))
        sync_backup_controls(from_toggle=False)

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(0, 6))

        tk.Label(
            frame,
            text="外部エディタ連携",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(0, 3))

        lbl_exe_path = tk.Label(
            frame,
            text="外部エディタ実行ファイルのパス:",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        )
        exe_row = tk.Frame(frame, bg=self.BG_CARD)
        exe_field = RoundedField(
            exe_row, bg_outer=self.BG_CARD, bg_field=self.BG_SURFACE, radius=7, height=26
        )
        exe_field.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 6))
        exe_entry = tk.Entry(
            exe_field.inner,
            textvariable=exe_var,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
        )
        exe_entry.pack(fill=tk.BOTH, expand=True)
        exe_entry.bind("<FocusIn>", lambda _e: exe_field.set_focus(True))
        exe_entry.bind("<FocusOut>", lambda _e: exe_field.set_focus(False))

        btn_browse_exe = RoundedButton(
            exe_row,
            text="参照...",
            command=browse_exe,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=76,
            height=26,
            radius=7,
        )
        btn_browse_exe.pack(side=tk.LEFT)

        lbl_exe_args = tk.Label(
            frame,
            text="起動オプション引数（任意・{filepath} 指定可）:",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        )
        args_field = RoundedField(
            frame, bg_outer=self.BG_CARD, bg_field=self.BG_SURFACE, radius=7, height=26
        )
        args_entry = tk.Entry(
            args_field.inner,
            textvariable=args_var,
            font=font_norm,
            bg=self.BG_SURFACE,
            fg=self.TEXT_MAIN,
            bd=0,
            highlightthickness=0,
        )
        args_entry.pack(fill=tk.BOTH, expand=True)
        args_entry.bind("<FocusIn>", lambda _e: args_field.set_focus(True))
        args_entry.bind("<FocusOut>", lambda _e: args_field.set_focus(False))

        lbl_cmd_prev = tk.Label(
            frame,
            text="実行コマンドプレビュー:",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        )
        prev_field = RoundedField(
            frame, bg_outer=self.BG_CARD, bg_field="#f1f5f9", radius=7, height=26
        )
        tk.Entry(
            prev_field.inner,
            textvariable=preview_var,
            state="readonly",
            readonlybackground="#f1f5f9",
            fg=self.TEXT_SUB,
            bd=0,
            highlightthickness=0,
            font=("Consolas", 9),
        ).pack(fill=tk.BOTH, expand=True)

        def sync_exec_controls():
            is_on = enabled_var.get()
            st = tk.NORMAL if is_on else tk.DISABLED
            fg_c = self.TEXT_SUB if is_on else "#94a3b8"
            bg_c = self.BG_SURFACE if is_on else "#f1f5f9"
            lbl_exe_path.config(fg=fg_c)
            lbl_exe_args.config(fg=fg_c)
            lbl_cmd_prev.config(fg=fg_c)
            exe_entry.config(state=st, fg=self.TEXT_MAIN if is_on else "#94a3b8", bg=bg_c)
            args_entry.config(state=st, fg=self.TEXT_MAIN if is_on else "#94a3b8", bg=bg_c)
            exe_field.set_focus(False)
            exe_field.set_field_bg(bg_c)
            args_field.set_focus(False)
            args_field.set_field_bg(bg_c)
            btn_browse_exe.set_state(st)

        ModernCheckbutton(
            frame,
            text="ダブルクリック時に外部エディタで開く",
            variable=enabled_var,
            bg_outer=self.BG_CARD,
            command=lambda: (update_preview(), sync_exec_controls()),
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 4))
        lbl_exe_path.pack(anchor="w")
        exe_row.pack(fill=tk.X, pady=(1, 4))
        lbl_exe_args.pack(anchor="w")
        args_field.pack(fill=tk.X, pady=(1, 4))
        lbl_cmd_prev.pack(anchor="w")
        prev_field.pack(fill=tk.X, pady=(1, 6))
        sync_exec_controls()

        exe_var.trace_add("write", update_preview)
        args_var.trace_add("write", update_preview)
        update_preview()

        def save_and_close():
            h_raw = dlg_hist_limit_var.get().strip()
            if not h_raw.isdigit() or int(h_raw) < 1:
                ModernDialog.show_warning(
                    dlg, "確認", "履歴保存件数は 1 以上の整数で入力してください。"
                )
                return
            g_raw = dlg_backup_gens_var.get().strip()
            if not g_raw.isdigit():
                ModernDialog.show_warning(
                    dlg, "確認", "保持世代数は 0 以上の整数で入力してください。"
                )
                return
            fs_raw = dlg_font_size_var.get().strip()
            if not fs_raw.isdigit() or not (8 <= int(fs_raw) <= 24):
                ModernDialog.show_warning(
                    dlg, "確認", "文字サイズは 8〜24 の整数で入力してください。"
                )
                return

            if not prompt_backup_dir_if_empty():
                return
            bk_dir_val = dlg_backup_dir_var.get().strip()

            ext_path_val = (
                dlg_syntax_ext_var.get().strip()
                if dlg_syntax_enabled_var.get()
                else self.syntax_ext_file_path
            )
            merged_specs, syn_err = load_merged_syntax_specs(ext_path_val)
            if syn_err:
                ModernDialog.show_warning(dlg, "確認", syn_err)
                return

            self.auto_save_texts_var.set(dlg_save_texts_var.get())
            self.auto_save_layout_var.set(dlg_save_layout_var.get())

            if is_auto_save_active():
                try:
                    ok_storage = self._apply_storage_change(
                        dlg_storage_fmt_var.get(), dlg_custom_path_var.get()
                    )
                    if not ok_storage:
                        return
                except OSError as exc:
                    ModernDialog.show_error(
                        dlg, "エラー", f"設定ファイルの保存先を変更できませんでした:\n{exc}"
                    )
                    return

            self.beginner_mode = dlg_beginner_var.get()
            self._refresh_beginner_badges()

            self.regex_enabled = dlg_regex_enabled_var.get()
            self.regex_mode = regex_mode_to_key(dlg_regex_mode_var.get())
            self.regex_multiline = dlg_regex_multiline_var.get()
            self.regex_dotall = dlg_regex_dotall_var.get()
            self.regex_ignorecase = dlg_regex_ignorecase_var.get()

            self.history_limit = int(h_raw)
            self.backup_max_gens = int(g_raw)
            self.editor_font_size = int(fs_raw)
            self.preview_before_replace = dlg_preview_var.get()
            self.confirm_search = dlg_confirm_search_var.get()
            self.confirm_replace = dlg_confirm_replace_var.get()
            self.sync_text_scroll = dlg_sync_scroll_var.get()
            self.zero_row_mode = dlg_zero_mode_var.get()
            self.special_glyph_enabled = dlg_special_glyph_var.get()
            self.entity_convert_enabled = dlg_entity_convert_var.get()

            self.syntax_ext_file_path = ext_path_val
            self.active_syntax_specs = merged_specs
            self.syntax_highlight_enabled = dlg_syntax_enabled_var.get()
            chosen_lang = dlg_syntax_lang_var.get()
            self.syntax_language = (
                chosen_lang
                if chosen_lang in self.active_syntax_specs
                else next(iter(self.active_syntax_specs.keys()), self.DEFAULT_SYNTAX_LANG)
            )

            dates_flag = bool(dlg_all_dates_var.get())
            m_flag = bool(dlg_mtime_var.get()) if dates_flag else False
            c_flag = bool(dlg_ctime_var.get()) if dates_flag else False
            a_flag = bool(dlg_atime_var.get()) if dates_flag else False
            any_date_sub = bool(m_flag or c_flag or a_flag)
            self.preserve_dates_var.set(any_date_sub)
            self.preserve_mtime_var.set(m_flag if any_date_sub else False)
            self.preserve_ctime_var.set(c_flag if any_date_sub else False)
            self.preserve_atime_var.set(a_flag if any_date_sub else False)

            self.backup_enabled = dlg_backup_var.get()
            self.backup_dir_path = bk_dir_val

            self.exec_option_enabled = enabled_var.get()
            self.exec_program_path = exe_var.get().strip()
            self.exec_extra_args = args_var.get().strip()

            self._apply_editor_font_size()
            self._save_all_ui_state_now()
            if self.storage_consent_granted:
                self._write_storage_locator()
            self.status_msg_var.set(
                f"設定を保存しました: {self.storage_path}"
                if self.storage_consent_granted
                else "設定を反映しました（メモリ動作中）"
            )
            dlg.destroy()

        RoundedButton(
            bottom_bar,
            text="バックアップを開く",
            command=self.open_backup_folder,
            bg_outer=self.BG_CARD,
            variant="subtle",
            width=124,
            height=28,
            radius=7,
            font=("Meiryo UI", 8),
        ).pack(side=tk.LEFT)

        RoundedButton(
            bottom_bar,
            text="キャンセル",
            command=dlg.destroy,
            bg_outer=self.BG_CARD,
            variant="secondary",
            width=84,
            height=28,
            radius=7,
        ).pack(side=tk.RIGHT)

        RoundedButton(
            bottom_bar,
            text="OK",
            command=save_and_close,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=80,
            height=28,
            radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT, padx=(0, 6))

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")

    def show_help_dialog(self):
        help_text = (
            "【基本的な使い方】\n"
            "1.「検索対象と条件」で対象フォルダ・フィルタ・除外パターン・文字コードを指定します。\n"
            "2.「検索するテキスト」「置き換えるテキスト」に複数行テキストを入力します。\n"
            "（右クリックメニューから入れ替えも可能）。\n"
            "3.「ツール」→「対象ファイルを検索」で一致ファイルを抽出し、\n"
            "「ツール」→「一括置換を実行」で一括置換します。\n"
            "（プレビュー自動表示がONの場合は先に差分画面が開きます）\n\n"
            "【レクチャーモード】\n"
            "・初回起動時に案内が表示され、いつでも『ヘルプ』→『レクチャーモード』から\n"
            "  プリセット・検索・プレビュー・一括置換・バックアップ復元の流れを体験できます（終了時に画面もクリアされます）。\n\n"
            "【ドラッグ＆ドロップ（D&D）】\n"
            "・対象フォルダ欄や一覧にフォルダ／ファイルをドロップすると、フォルダ指定や一覧追加ができます。\n"
            "・検索／置換テキスト欄にファイルをドロップすると、中身を読み込めます。\n\n"
            "【バックアップ・復元】\n"
            "・既定でバックアップが有効になっており、相対パスを維持して「バックアップフォルダ」に保存されます。\n"
            "・「ツール」→「バックアップから復元...」から世代やファイル単位で復元できます。\n\n"
            "【ビギナーサポート(初心者向けの表示)】\n"
            "・ビギナーモードON時は各項目横に「ヘルプバッジ」が表示され、\n"
            "  クリックすると各項目の解説が開きます。\n\n"
            "【表示のカスタマイズ】\n"
            "・シンタックスハイライト：主要プログラム10言語のコード色分けを行えます。\n"
            "・お好みで外部JSON定義ファイルを読み込んで、表示をカスタマイズすることもできます。\n"
            "・文字サイズ調整：設定画面から文字サイズの調節ができます。\n"
            "・絵文字・特殊文字のグラフィカル強調表示のON/OFFができます。\n"
            "  ※ 絵文字の直接入力はIMEの仕様上うまくいかないため、コピー＆ペースト（コピペ）で\n"
            "     入力してください。\n\n"
            "【一覧のキーボード＆複数行操作】\n"
            "・Delete キー：選択中の行をリストから除外（確認あり）\n"
            "・Ctrl + A / Ctrl + I：全行選択 / 選択状態の反転\n"
            "・Ctrl + Shift + A / Ctrl + Shift + I：全チェック / チェック状態の反転\n"
            "・Shift + クリック：範囲内のチェックを一括切替\n"
            "・Ctrl + クリック：複数行を選択\n"
            "・Space キー：選択中すべての行のチェックを一括切替"
        )
        ModernDialog.show_info(self.root, "操作ガイド", help_text)

    def show_about_dialog(self):
        current_year = datetime.datetime.now().year
        about_text = (
            "MultiTextReplacer - 複数行テキスト一括置換ツール\n"
            f"バージョン: {APP_VERSION}\n"
            "（Unicode / 特殊文字対応・複数行一括置換ユーティリティ）\n\n"
            "【開発ステータス】\n"
            "  継続開発中（Active Development）\n"
            "  必要に応じて改善・機能追加や不具合修正を行っています。\n\n"
            "対応文字コード:\n"
            "  UTF-8 / UTF-8(BOM付) / Shift_JIS(CP932) / EUC-JP\n\n"
            "------------------------------------------------------------\n"
            "【LICENSE】\n"
            f"Copyright (c) 2016-{current_year} しくいちの散歩道\n"
            "作者名 : しくいち\n"
            "連絡先 : software@491mhz.net\n\n"
            "リポジトリ : https://github.com/shikuichi/MultiTextReplacer\n\n"
            "本ソフトウェアは GNU General Public License v3 (GNUv3) に基づき配布しています。\n"
            "各自での改変・バグ修正・再配布は自由に行えます。\n\n"
            "------------------------------------------------------------\n"
            "【謝辞 / Special Thanks】\n"
            "本ソフトの操作体系およびワークフロー設計にあたっては、\n"
            "株式会社ドリームハイブ様制作の「GrepReplace」の\n"
            "優れた使い心地に深く感銘を受け、参考にさせていただきました。\n\n"
            "また、本アプリの公開・配布につきましては、\n"
            "作者様へ事前にご相談のうえ、温かいご快諾と許諾をいただいております。\n"
            "素晴らしいツールの開発・公開ならびに多大なるご厚意に、\n"
            "心より深く感謝申し上げます。\n\n"
            "※本ソフトは独自に新規開発された別プログラムであり、\n"
            " 株式会社ドリームハイブ様の公式製品ではありません。"
        )
        ModernDialog.show_info(self.root, "このアプリについて", about_text, wraplength=620)

    def on_exit(self):
        if self.is_running:
            if not ModernDialog.ask_yes_no(
                self.root,
                "終了の確認",
                "現在処理を実行中です。中断して終了しますか？",
                confirm_text="中断して終了",
                cancel_text="続ける",
            ):
                return
            self.stop_event.set()
        self._cleanup_demo_temp_dir()
        self._save_all_ui_state_now()
        if self.storage_consent_granted:
            self._write_storage_locator()
        try:
            self.root.destroy()
        except tk.TclError:
            pass

    def select_folder(self):
        selected = filedialog.askdirectory()
        if selected:
            normalized = os.path.normpath(selected)
            self.dir_var.set(normalized)
            self._add_history("dir", normalized)
            self._load_history_to_combos()
            self._schedule_save_layout()

    def show_text_helper_menu(self, event, is_before: bool):
        target_widget = self.before_text if is_before else self.after_text
        hist_cat = "before_text_hist" if is_before else "after_text_hist"

        items = [
            {
                "label": "テキストファイルから読込...",
                "command": lambda: self._load_text_from_file(target_widget),
            },
            {
                "label": "保存済みの入力履歴から読込",
                "submenu": self._build_text_history_items(target_widget, hist_cat),
            },
            {
                "label": "プリセットから読込",
                "submenu": self._build_preset_submenu_items(),
            },
            {
                "label": "プリセット管理...",
                "command": self.open_preset_dialog,
            },
            {"type": "separator"},
            {
                "label": "入力内容をクリア",
                "command": lambda: self._replace_text_widget_content(target_widget, ""),
            },
        ]
        popup = ModernPopupMenu(self.root, items=items, min_width=235, bg_outer=self.BG_APP)
        serial = getattr(event, "serial", None)
        popup.show_at(event.x_root, event.y_root, event_serial=serial)
        return "break"

    def _load_text_from_file(self, widget: tk.Text):
        filepath = filedialog.askopenfilename(
            filetypes=[("テキストファイル", "*.txt;*.html;*.csv;*.md"), ("すべてのファイル", "*.*")]
        )
        if not filepath:
            return
        content, _ = self._read_file_with_encoding(filepath, "自動判別")
        if content is not None:
            content = self._maybe_convert_dependent_entities(
                content, f"ファイル「{os.path.basename(filepath)}」"
            )
            self._replace_text_widget_content(widget, content)
        else:
            ModernDialog.show_error(
                self.root, "エラー", "ファイルの文字コードを判別できませんでした。"
            )

    def clear_file_list(self):
        self.tree.delete(*self.tree.get_children())
        self.item_data.clear()
        self.last_anchor_item = None
        if hasattr(self, "tree_title_var"):
            self.tree_title_var.set("抽出ファイル一覧")
        self._update_count_status()
        self._safe_ui_after(10, self._refresh_tree_scrollbars)

    def _update_count_status(self):
        total = len(self.tree.get_children())
        self.status_count_var.set(f"抽出ファイル数: {total}")

    def _refresh_tree_scrollbars(self):
        if not hasattr(self, "tree") or not self._is_ui_alive():
            return
        try:
            self.tree.update_idletasks()
            if hasattr(self, "tree_vsb"):
                y_first, y_last = self.tree.yview()
                self.tree_vsb.set(y_first, y_last)
            if hasattr(self, "tree_hsb"):
                x_first, x_last = self.tree.xview()
                self.tree_hsb.set(x_first, x_last)
        except tk.TclError:
            pass

    @staticmethod
    def _looks_like_binary_file(filepath: str, sample_bytes: int = 4096) -> bool:
        try:
            with open(filepath, "rb") as bf:
                chunk = bf.read(sample_bytes)
            if not chunk:
                return False
            if b"\x00" in chunk:
                return True
            return False
        except OSError:
            return True

    def _read_file_with_encoding(
        self, filepath: str, enc_option: str
    ) -> tuple[str | None, str | None]:
        if enc_option == "自動判別" and self._looks_like_binary_file(filepath):
            return None, None

        enc_map = {
            "UTF-8": ["utf-8"],
            "UTF-8 (BOM付)": ["utf-8-sig"],
            "Shift_JIS (CP932)": ["cp932"],
            "EUC-JP": ["euc_jp"],
            "自動判別": ["utf-8-sig", "utf-8", "cp932", "euc_jp"],
        }
        candidates = enc_map.get(enc_option, ["utf-8-sig", "utf-8", "cp932"])

        for enc in candidates:
            try:
                with open(filepath, "r", encoding=enc, newline="") as f:
                    text = f.read()
                if enc_option == "自動判別" and enc in ("cp932", "euc_jp") and "\ufffd" in text:
                    continue
                return text, enc
            except (UnicodeDecodeError, LookupError, OSError):
                continue
        return None, None

    def _detect_original_newline(self, text: str) -> str:
        if "\r\n" in text:
            return "\r\n"
        if "\n" in text:
            return "\n"
        if "\r" in text:
            return "\r"
        return "\r\n"

    def _newline_label(self, nl: str) -> str:
        if nl == "\r\n":
            return "CRLF"
        if nl == "\n":
            return "LF"
        if nl == "\r":
            return "CR"
        return "-"

    @staticmethod
    def _apply_target_newline(text: str, original_nl: str, newline_choice: str) -> str:
        nl_map = {
            "変更しない": original_nl,
            "CRLF": "\r\n",
            "CRLF (Windows)": "\r\n",
            "LF": "\n",
            "LF (Unix/Mac)": "\n",
            "CR": "\r",
            "CR (旧Mac)": "\r",
        }
        target_nl = nl_map.get(newline_choice, original_nl)
        normalized = text.replace("\r\n", "\n").replace("\r", "\n")
        return normalized.replace("\n", target_nl)

    def _set_running_state(self, running: bool):
        self.is_running = running
        if running:
            self.stop_event.clear()
            self.btn_search.set_state(tk.DISABLED)
            self.btn_replace.set_state(tk.DISABLED)
            self.btn_search_stop.set_state(tk.NORMAL)
            self.btn_replace_stop.set_state(tk.NORMAL)
            self.progress.pack(fill=tk.X, padx=14, pady=(2, 6))
            self.progress.start(12)
            self._start_loader()
        else:
            self.btn_search.set_state(tk.NORMAL)
            self.btn_replace.set_state(tk.NORMAL)
            self.btn_search_stop.set_state(tk.DISABLED)
            self.btn_replace_stop.set_state(tk.DISABLED)
            self.progress.stop()
            self.progress["value"] = 0
            self.progress.pack_forget()
            self._stop_loader()

    def request_stop(self):
        if not self.is_running:
            return
        if ModernDialog.ask_yes_no(
            self.root,
            "処理の中断",
            "現在実行中の処理を中断しますか？",
            confirm_text="中断する",
            cancel_text="続行する",
        ):
            self.stop_event.set()
            self.status_msg_var.set("中断処理を要求しました...")

    def start_search(self):
        if self.is_running:
            return
        target_dir = self.dir_var.get().strip()
        if not target_dir or not os.path.isdir(target_dir):
            ModernDialog.show_warning(self.root, "確認", "有効な検索対象フォルダを指定してください。")
            return

        search_str = self.before_text.get("1.0", "end-1c")
        if not search_str:
            ModernDialog.show_warning(self.root, "確認", "「検索するテキスト」を入力してください。")
            return

        compiled_pat, reg_err = self._prepare_search_matcher(search_str)
        if reg_err:
            ModernDialog.show_error(self.root, "正規表現エラー", reg_err)
            return

        normalized_dir = os.path.normpath(target_dir)
        sub_label = "含む" if self.sub_var.get() else "含まない"
        exclude_disp = self.exclude_var.get().strip() or "(なし)"
        if self.confirm_search:
            if not ModernDialog.ask_yes_no(
                self.root,
                "検索開始の確認",
                f"以下の条件でファイル検索を開始しますか？\n\n"
                f"・対象フォルダ: {normalized_dir}\n"
                f"・サブフォルダ: {sub_label}\n"
                f"・ファイル名フィルタ: {self.filter_var.get()}\n"
                f"・除外パターン: {exclude_disp}\n"
                f"・読み込み文字コード: {self.encoding_var.get()}",
                confirm_text="検索開始",
                cancel_text="キャンセル",
                variant="primary",
            ):
                return

        self._add_history("dir", normalized_dir)
        self._add_history("filter", self.filter_var.get())
        self._add_history("exclude", self.exclude_var.get())
        self._add_history("before_text_hist", search_str, strip_ws=False)
        self._load_history_to_combos()
        self._save_all_ui_state_now()

        self.clear_file_list()
        self._set_running_state(True)
        self.status_msg_var.set("対象ファイルを検索しています...")
        abs_backup_root = os.path.abspath(self._get_backup_root_dir())
        search_snapshot = {
            "target_dir": os.path.abspath(normalized_dir),
            "include_sub": bool(self.sub_var.get()),
            "filter_str": self.filter_var.get(),
            "exclude_str": self.exclude_var.get(),
            "enc_option": self.encoding_var.get(),
            "search_str": search_str,
            "compiled_pat": compiled_pat,
            "backup_root_abs": abs_backup_root,
        }

        thread = threading.Thread(
            target=self._worker_search,
            args=(
                search_snapshot["target_dir"],
                search_snapshot["include_sub"],
                search_snapshot["filter_str"],
                search_snapshot["exclude_str"],
                search_snapshot["enc_option"],
                search_snapshot["search_str"],
                search_snapshot["compiled_pat"],
                search_snapshot["backup_root_abs"],
                self.stop_event,
            ),
            daemon=True,
        )
        thread.start()

    @staticmethod
    def _split_pattern_list(raw_patterns: str) -> list[str]:
        normalized = (
            (raw_patterns or "")
            .replace("；", ";")
            .replace("，", ",")
            .replace(",", ";")
        )
        return [p.strip() for p in normalized.split(";") if p.strip()]

    def _is_excluded(self, name: str, full_path: str, exclude_patterns: list[str]) -> bool:
        for pat in exclude_patterns:
            if fnmatch.fnmatch(name, pat) or fnmatch.fnmatch(full_path, pat):
                return True
        return False

    def _is_inside_or_same_path(self, candidate_path: str, parent_dir: str) -> bool:
        try:
            c_abs = os.path.abspath(candidate_path)
            p_abs = os.path.abspath(parent_dir)
            common = os.path.commonpath([p_abs, c_abs])
            return os.path.normcase(common) == os.path.normcase(p_abs)
        except ValueError:
            return False

    def _worker_search(
        self,
        target_dir: str,
        include_sub: bool,
        filter_str: str,
        exclude_str: str,
        enc_option: str,
        search_str: str,
        compiled_pat: re.Pattern | None,
        backup_root_abs: str,
        stop_ev: threading.Event,
    ):
        patterns = self._split_pattern_list(filter_str)
        if not patterns:
            patterns = ["*.*"]

        excludes = self._split_pattern_list(exclude_str)

        norm_search = search_str.replace("\r\n", "\n").replace("\r", "\n")
        found_files = 0
        total_hits = 0
        pending_rows: list[tuple] = []
        batch_size = 25
        worker_error: str | None = None

        def _flush_pending_rows():
            if not pending_rows:
                return
            chunk = list(pending_rows)
            pending_rows.clear()
            self._safe_ui_after(0, self._append_tree_rows_batch, chunk)

        try:
            for root_path, dirs, files in os.walk(target_dir, followlinks=False):
                if stop_ev.is_set():
                    break
                if not include_sub:
                    dirs.clear()
                else:
                    kept_dirs = []
                    for dname in dirs:
                        d_full = os.path.join(root_path, dname)
                        if self._is_inside_or_same_path(
                            d_full, backup_root_abs
                        ) or self._is_inside_or_same_path(backup_root_abs, d_full):
                            continue
                        if excludes and self._is_excluded(dname, d_full, excludes):
                            continue
                        kept_dirs.append(dname)
                    dirs[:] = kept_dirs

                for fname in files:
                    if stop_ev.is_set():
                        break
                    full_path = os.path.join(root_path, fname)
                    if self._is_inside_or_same_path(full_path, backup_root_abs):
                        continue
                    if excludes and self._is_excluded(fname, full_path, excludes):
                        continue
                    if not any(fnmatch.fnmatch(fname, pat) for pat in patterns):
                        continue

                    content, detected_enc = self._read_file_with_encoding(full_path, enc_option)
                    if content is None or detected_enc is None:
                        continue

                    norm_content = content.replace("\r\n", "\n").replace("\r", "\n")
                    if compiled_pat is not None:
                        hit_count = len(list(compiled_pat.finditer(norm_content)))
                    else:
                        hit_count = norm_content.count(norm_search)
                    if hit_count > 0:
                        found_files += 1
                        total_hits += hit_count
                        nl_label = self._newline_label(self._detect_original_newline(content))
                        try:
                            st = os.stat(full_path)
                            snap_meta = {"mtime_ns": st.st_mtime_ns, "size": st.st_size}
                        except OSError:
                            snap_meta = None
                        pending_rows.append(
                            (
                                fname,
                                root_path,
                                full_path,
                                hit_count,
                                detected_enc,
                                nl_label,
                                snap_meta,
                            )
                        )
                        if len(pending_rows) >= batch_size:
                            _flush_pending_rows()
        except Exception as exc:
            worker_error = f"{type(exc).__name__}: {exc}"
        finally:
            _flush_pending_rows()

        self._safe_ui_after(
            0, self._finish_search, found_files, total_hits, stop_ev.is_set(), worker_error
        )

    def _append_tree_rows_batch(self, rows: list[tuple]):
        for row_args in rows:
            self._append_tree_row(*row_args)

    def _append_tree_row(
        self,
        fname: str,
        folder_path: str,
        full_path: str,
        hit_count: int,
        enc: str,
        nl_label: str,
        file_meta: dict | None = None,
        added_via_dnd: bool = False,
    ):
        row_idx = len(self.tree.get_children())
        tag = "evenrow" if row_idx % 2 == 0 else "oddrow"
        item_id = self.tree.insert(
            "",
            tk.END,
            text="",
            image=self.img_checked,
            values=("未処理", fname, folder_path, hit_count, enc, nl_label),
            tags=(tag,),
        )
        self.item_data[item_id] = {
            "checked": True,
            "full_path": full_path,
            "encoding": enc,
            "file_meta": file_meta,
            "added_via_dnd": bool(added_via_dnd),
        }
        self._update_count_status()
        self._safe_ui_after(10, self._refresh_tree_scrollbars)

    def _has_dnd_added_files(self) -> bool:
        return any(
            info.get("added_via_dnd") and info.get("checked") and os.path.isfile(info.get("full_path", ""))
            for info in self.item_data.values()
        )

    def _finish_search(
        self,
        found_files: int,
        total_hits: int,
        stopped: bool,
        worker_error: str | None = None,
    ):
        self._set_running_state(False)
        self._update_count_status()
        self._safe_ui_after(0, self._update_column_dividers)

        if worker_error:
            self.status_msg_var.set(f"検索中にエラーが発生しました: {worker_error}")
            ModernDialog.show_error(
                self.root,
                "検索エラー",
                f"検索処理中に予期しないエラーが発生しました。\n\n{worker_error}",
            )
            return

        if stopped:
            self.status_msg_var.set(f"検索を中断しました（抽出: {found_files}ファイル）")
            ModernDialog.show_info(
                self.root,
                "検索中断",
                f"検索処理を中断しました。\n\n途中までに一致したファイル数: {found_files} 件（合計 {total_hits} 箇所）",
            )
            return

        if found_files == 0:
            self.clear_file_list()
            self.status_msg_var.set("条件に一致するファイルはありませんでした")
            ModernDialog.show_info(
                self.root,
                "検索完了",
                "条件に一致するファイルは見つかりませんでした。",
            )
            return

        self.status_msg_var.set(
            f"検索完了: {found_files} ファイル（合計 {total_hits} 箇所）"
        )
        self._safe_ui_after(20, self._refresh_tree_scrollbars)
        ModernDialog.show_success(
            self.root,
            "検索完了",
            f"検索が完了しました。\n\n・一致ファイル数: {found_files} 件\n・合計一致箇所数: {total_hits} 箇所",
        )

    def _collect_externally_modified_targets(
        self, targets: list[tuple[str, dict]]
    ) -> list[str]:
        changed_names: list[str] = []
        for _, info in targets:
            meta = info.get("file_meta")
            full_path = info.get("full_path", "")
            if not meta or not os.path.isfile(full_path):
                continue
            try:
                st = os.stat(full_path)
                if st.st_mtime_ns != meta.get("mtime_ns") or st.st_size != meta.get("size"):
                    changed_names.append(os.path.basename(full_path))
            except OSError:
                continue
        return changed_names

    def start_replace(self):
        if self.is_running:
            return
        targets = [
            (item_id, copy.deepcopy(info))
            for item_id, info in self.item_data.items()
            if info["checked"] and os.path.isfile(info["full_path"])
        ]
        if not targets:
            ModernDialog.show_warning(
                self.root, "確認", "置換対象のファイルがチェックされていません。"
            )
            return

        target_dir = self.dir_var.get().strip()
        has_valid_dir = bool(target_dir and os.path.isdir(target_dir))
        if not has_valid_dir and not self._has_dnd_added_files():
            ModernDialog.show_warning(
                self.root,
                "確認",
                "対象フォルダが指定されていないか、D&Dで追加された有効な対象ファイルがありません。",
            )
            return

        changed_files = self._collect_externally_modified_targets(targets)
        if changed_files:
            preview_list = "\n".join(f"・{n}" for n in changed_files[:8])
            more_note = (
                f"\n（ほか {len(changed_files) - 8} 件）" if len(changed_files) > 8 else ""
            )
            if not ModernDialog.ask_yes_no(
                self.root,
                "外部変更の検知確認",
                "検索後、以下のファイルが外部エディタ等で更新・保存されている可能性があります。\n"
                "現在のファイル内容に対して置換を続行しますか？（再検索して一覧を更新することもできます）\n\n"
                f"{preview_list}{more_note}",
                confirm_text="このまま続行",
                cancel_text="一旦中止",
                variant="primary",
            ):
                return

        search_str = self.before_text.get("1.0", "end-1c")
        replace_str = self.after_text.get("1.0", "end-1c")
        if self.entity_convert_enabled and replace_str and find_machine_dependent_chars(replace_str):
            converted_replace = self._maybe_convert_dependent_entities(
                replace_str, "置き換えるテキスト"
            )
            if converted_replace != replace_str:
                replace_str = converted_replace
                self._replace_text_widget_content(self.after_text, replace_str)
        if not search_str:
            ModernDialog.show_warning(self.root, "確認", "「検索するテキスト」を入力してください。")
            return

        compiled_pat, reg_err = self._prepare_search_matcher(search_str)
        if reg_err:
            ModernDialog.show_error(self.root, "正規表現エラー", reg_err)
            return

        incompat = self._find_incompatible_encoding_chars(
            replace_str, targets, self.encoding_var.get()
        )
        if incompat:
            sample_disp = "、".join(
                f"「{ch}」({enc_n})" for ch, enc_n in incompat[:8]
            )
            if not ModernDialog.ask_yes_no(
                self.root,
                "文字コード互換性の確認",
                "置換後テキストに、対象ファイルの文字コードでそのまま保存できない文字が含まれています。\n"
                f"該当: {sample_disp}\n\n"
                "このまま置換を続行しますか？（未対応文字は変換失敗やエラーの原因になります）",
                confirm_text="続行する",
                cancel_text="中止する",
                variant="primary",
            ):
                return

        empty_replace_note = (
            "\n※「置き換えるテキスト」が空欄のため、一致箇所を削除（空文字に置換）します。"
            if replace_str == ""
            else ""
        )
        backup_note = "\n・バックアップ: 有効" if self.backup_enabled else "\n・バックアップ: オフ"

        if self.confirm_replace:
            if not ModernDialog.ask_yes_no(
                self.root,
                "一括置換の実行確認",
                f"チェックされているファイルに対して一括置換を実行しますか？{empty_replace_note}\n\n"
                f"・置換対象ファイル数: {len(targets)} 件\n"
                f"・読み込み文字コード: {self.encoding_var.get()}\n"
                f"・保存時の改行コード: {self.newline_var.get()}\n"
                f"・{self._get_date_mode_summary()}{backup_note}",
                confirm_text="置換実行",
                cancel_text="キャンセル",
                variant="success",
            ):
                return

        if self.preview_before_replace:
            self.open_replace_preview_dialog(proceed_to_replace=True)
            return

        self._execute_replace_worker(targets, search_str, replace_str, compiled_pat=compiled_pat)

    def _execute_replace_worker(
        self,
        targets: list[tuple[str, dict]],
        search_str: str,
        replace_str: str,
        compiled_pat: re.Pattern | None = None,
    ):
        if compiled_pat is None:
            pat_chk, reg_err = self._prepare_search_matcher(search_str)
            if reg_err:
                ModernDialog.show_error(self.root, "正規表現エラー", reg_err)
                return
            compiled_pat = pat_chk

        eff_mtime, eff_ctime, eff_atime = self._get_effective_date_flags()
        self._add_history("before_text_hist", search_str, strip_ws=False)
        if replace_str:
            self._add_history("after_text_hist", replace_str, strip_ws=False)
        self._save_all_ui_state_now()

        self._set_running_state(True)
        self.status_msg_var.set("一括置換を実行しています...")
        stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S_%f")
        run_folder_name = f"{_BACKUP_FOLDER_PREFIX}{stamp}"
        search_root_snapshot = self.dir_var.get().strip()

        worker_cfg = {
            "enc_option": self.encoding_var.get(),
            "newline_choice": self.newline_var.get(),
            "eff_mtime": eff_mtime,
            "eff_ctime": eff_ctime,
            "eff_atime": eff_atime,
            "regex_enabled": bool(self.regex_enabled),
            "regex_mode": regex_mode_to_key(self.regex_mode),
            "regex_multiline": bool(self.regex_multiline),
            "regex_dotall": bool(self.regex_dotall),
            "regex_ignorecase": bool(self.regex_ignorecase),
            "compiled_pat": compiled_pat,
            "backup_enabled": bool(self.backup_enabled),
            "backup_root_init": self._get_backup_root_dir(),
            "backup_max_gens": int(self.backup_max_gens),
            "filter_text": self.filter_var.get(),
            "exclude_text": self.exclude_var.get(),
            "date_summary": self._get_date_mode_summary(),
        }

        thread = threading.Thread(
            target=self._worker_replace,
            args=(
                targets,
                search_str,
                replace_str,
                run_folder_name,
                search_root_snapshot,
                worker_cfg,
                self.stop_event,
            ),
            daemon=True,
        )
        thread.start()

    def _worker_replace(
        self,
        targets: list[tuple[str, dict]],
        search_str: str,
        replace_str: str,
        run_folder_name: str,
        search_root_snapshot: str,
        worker_cfg: dict,
        stop_ev: threading.Event,
    ):
        norm_search = search_str.replace("\r\n", "\n").replace("\r", "\n")
        norm_replace = replace_str.replace("\r\n", "\n").replace("\r", "\n")
        total_targets = len(targets)
        processed_files = 0
        replaced_files = 0
        skipped_zero_files = 0
        total_replaced_count = 0
        error_files = 0
        did_backup = False
        active_backup_root: str | None = None
        backed_up_records: list[dict] = []
        worker_error: str | None = None

        enc_option = worker_cfg["enc_option"]
        newline_choice = worker_cfg["newline_choice"]
        eff_mtime = worker_cfg["eff_mtime"]
        eff_ctime = worker_cfg["eff_ctime"]
        eff_atime = worker_cfg["eff_atime"]
        backup_enabled = worker_cfg["backup_enabled"]
        current_bk_root = worker_cfg["backup_root_init"]

        def _publish_replace_progress():
            self._safe_ui_after(
                0,
                self.status_msg_var.set,
                f"一括置換を実行中...（{processed_files}/{total_targets} 件処理 / 更新 {replaced_files} 件）",
            )

        try:
            for item_id, info in targets:
                if stop_ev.is_set():
                    break

                processed_files += 1
                full_path = info["full_path"]

                content, used_enc = self._read_file_with_encoding(full_path, enc_option)
                if content is None or used_enc is None:
                    error_files += 1
                    self._safe_ui_after(0, self._mark_row_error, item_id)
                else:
                    original_nl = self._detect_original_newline(content)
                    norm_content = content.replace("\r\n", "\n").replace("\r", "\n")
                    count, replaced_norm, rep_err = count_and_replace_text(
                        norm_content=norm_content,
                        search_str=search_str,
                        replace_str=replace_str,
                        regex_enabled=worker_cfg["regex_enabled"],
                        regex_mode=worker_cfg["regex_mode"],
                        regex_multiline=worker_cfg["regex_multiline"],
                        regex_dotall=worker_cfg["regex_dotall"],
                        regex_ignorecase=worker_cfg["regex_ignorecase"],
                        compiled_pattern=worker_cfg.get("compiled_pat"),
                    )
                    if rep_err:
                        worker_error = rep_err
                        error_files += 1
                        self._safe_ui_after(0, self._mark_row_error, item_id)
                        break

                    if count <= 0:
                        skipped_zero_files += 1
                        self._safe_ui_after(0, self._mark_row_skipped, item_id)
                    else:
                        final_content = self._apply_target_newline(
                            replaced_norm, original_nl, newline_choice
                        )

                        if final_content == content:
                            skipped_zero_files += 1
                            self._safe_ui_after(0, self._mark_row_skipped, item_id)
                        else:
                            snapshot = (
                                capture_file_dates(full_path)
                                if (eff_mtime or eff_ctime or eff_atime)
                                else None
                            )
                            new_nl_label = self._newline_label(
                                self._detect_original_newline(final_content)
                            )
                            try:
                                rel_path = self._compute_backup_relative_path(
                                    full_path, base_root=search_root_snapshot
                                )
                                if backup_enabled:
                                    saved_bk_root = self._create_backup_if_enabled(
                                        full_path,
                                        run_folder_name,
                                        base_root=search_root_snapshot,
                                        backup_root_override=current_bk_root,
                                    )
                                    if saved_bk_root:
                                        current_bk_root = saved_bk_root
                                        active_backup_root = saved_bk_root
                                        did_backup = True
                                        backed_up_records.append(
                                            {
                                                "rel_path": rel_path,
                                                "full_path": full_path,
                                                "count": count,
                                            }
                                        )

                                with open(full_path, "w", encoding=used_enc, newline="") as f:
                                    f.write(final_content)

                                if snapshot is not None:
                                    restore_file_dates(
                                        full_path,
                                        snapshot,
                                        preserve_mtime=eff_mtime,
                                        preserve_ctime=eff_ctime,
                                        preserve_atime=eff_atime,
                                    )

                                replaced_files += 1
                                total_replaced_count += count
                                self._safe_ui_after(
                                    0,
                                    self._mark_row_replaced,
                                    item_id,
                                    count,
                                    used_enc,
                                    new_nl_label,
                                )
                            except OSError:
                                error_files += 1
                                self._safe_ui_after(0, self._mark_row_error, item_id)

                if processed_files % 10 == 0 or processed_files == total_targets:
                    _publish_replace_progress()
        except Exception as exc:
            worker_error = f"{type(exc).__name__}: {exc}"

        if did_backup and active_backup_root:
            self._write_backup_metadata(
                run_folder_name=run_folder_name,
                search_root=search_root_snapshot,
                search_str=search_str,
                replace_str=replace_str,
                backed_up_records=backed_up_records,
                stopped=stop_ev.is_set(),
                backup_root_override=active_backup_root,
                filter_text=worker_cfg["filter_text"],
                exclude_text=worker_cfg["exclude_text"],
                encoding_text=enc_option,
                newline_text=newline_choice,
                date_summary=worker_cfg["date_summary"],
                eff_m=eff_mtime,
                eff_c=eff_ctime,
                eff_a=eff_atime,
            )
            self._prune_old_backups(
                active_backup_root, max_gens=worker_cfg["backup_max_gens"]
            )

        self._safe_ui_after(
            0,
            self._finish_replace,
            replaced_files,
            skipped_zero_files,
            total_replaced_count,
            error_files,
            stop_ev.is_set(),
            worker_error,
        )

    def _mark_row_replaced(self, item_id: str, count: int, used_enc: str, nl_label: str):
        if item_id in self.item_data:
            vals = list(self.tree.item(item_id, "values"))
            vals[0] = "置換済"
            vals[3] = count
            vals[4] = used_enc
            vals[5] = nl_label
            self.tree.item(item_id, values=vals)
            try:
                st = os.stat(self.item_data[item_id]["full_path"])
                self.item_data[item_id]["file_meta"] = {
                    "mtime_ns": st.st_mtime_ns,
                    "size": st.st_size,
                }
            except OSError:
                pass

    def _mark_row_skipped(self, item_id: str):
        if item_id not in self.item_data:
            return
        if self.zero_row_mode == "一覧から除外する":
            if self.last_anchor_item == item_id:
                self.last_anchor_item = None
            del self.item_data[item_id]
            self.tree.delete(item_id)
            self._refresh_row_stripes()
            self._update_count_status()
        else:
            vals = list(self.tree.item(item_id, "values"))
            vals[0] = "未変更"
            self.tree.item(item_id, values=vals)

    def _mark_row_error(self, item_id: str):
        if item_id in self.item_data:
            vals = list(self.tree.item(item_id, "values"))
            vals[0] = "エラー"
            self.tree.item(item_id, values=vals)

    def _finish_replace(
        self,
        replaced_files: int,
        skipped_zero_files: int,
        total_replaced_count: int,
        error_files: int,
        stopped: bool,
        worker_error: str | None = None,
    ):
        self._set_running_state(False)
        if worker_error:
            self.status_msg_var.set(f"置換中にエラーが発生しました: {worker_error}")
            ModernDialog.show_error(
                self.root,
                "置換エラー",
                f"一括置換処理中に予期しないエラーが発生しました。\n\n{worker_error}",
            )
            return

        error_note = f"\n・エラー発生ファイル数: {error_files} 件" if error_files > 0 else ""

        if stopped:
            self.status_msg_var.set(
                f"置換を中断しました（置換完了: {replaced_files}ファイル / 未書き込み: {skipped_zero_files}ファイル）"
            )
            ModernDialog.show_info(
                self.root,
                "置換中断",
                f"一括置換を中断しました。\n\n"
                f"・中断までに置換完了したファイル数: {replaced_files} 件\n"
                f"・合計置換箇所数: {total_replaced_count} 箇所\n"
                f"・置換0件のため未書き込み: {skipped_zero_files} 件\n"
                f"・{self._get_date_mode_summary()}{error_note}",
            )
        else:
            self.status_msg_var.set(
                f"置換が完了しました（{replaced_files}ファイル更新 / {skipped_zero_files}ファイル未書き込み）"
            )
            ModernDialog.show_success(
                self.root,
                "一括置換完了",
                f"一括置換が完了しました。\n\n"
                f"・置換完了ファイル数: {replaced_files} 件\n"
                f"・合計置換箇所数: {total_replaced_count} 箇所\n"
                f"・置換0件のため未書き込み: {skipped_zero_files} 件\n"
                f"・{self._get_date_mode_summary()}{error_note}",
            )


if __name__ == "__main__":
    enable_high_dpi_and_modern_window()
    main_root = tk.Tk()
    app = MultiTextReplacerApp(main_root)
    main_root.mainloop()
