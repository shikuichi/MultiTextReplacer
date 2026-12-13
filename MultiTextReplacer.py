# Application: MultiTextReplacer - 複数行テキスト一括置換
# Version: 1.5.0.0
#
# Copyright (c) 2016-2026 しくいちの散歩道
# License: GNU General Public License v3 (GPLv3)
# Repository: https://github.com/shikuichi/MultiTextReplacer

APP_VERSION = "1.5.0.0"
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
import zlib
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
_MAX_JSON_STORE_BYTES = 64 * 1024 * 1024
_MAX_EXTERNAL_JSON_BYTES = 8 * 1024 * 1024
_MAX_BACKUP_MANIFEST_BYTES = 16 * 1024 * 1024
_ENTITY_REFERENCE_PATTERN = re.compile(
    r"^&(?:#\d{1,7}|#[xX][0-9A-Fa-f]{1,6}|[A-Za-z][A-Za-z0-9-]{0,31});$"
)
_EXECUTABLE_EXTENSIONS = {
    ".exe", ".com", ".bat", ".cmd", ".scr", ".lnk", ".ps1", ".vbs",
    ".vbe", ".js", ".jse", ".wsf", ".wsh", ".msi", ".msp", ".hta",
    ".cpl", ".jar", ".reg",
}


def _safe_float(value, default: float = 0.0) -> float:
    """外部入力由来の値を有限の float へ安全に変換する"""
    try:
        result = float(value)
    except (TypeError, ValueError):
        return default
    return result if math.isfinite(result) else default


# パス包含判定は文字列の前方一致では行わない。.. やシンボリックリンク、
# Windows の大文字小文字・8.3形式などで「見た目は配下だが実体は外」を
# 見逃すため、必ず実パス（realpath）へ正規化してから判定する。
# バックアップ復元・再帰削除・除外判定など、範囲外アクセスを防ぐ
# すべての箇所でこの前提を崩さないこと。
def _is_path_inside(child_path: str, parent_dir: str) -> bool:
    """実パス（リンク解決後）で child が parent 配下（同一含む）か判定する"""
    try:
        child_real = os.path.realpath(os.path.abspath(child_path))
        parent_real = os.path.realpath(os.path.abspath(parent_dir))
        common = os.path.commonpath([parent_real, child_real])
        return os.path.normcase(common) == os.path.normcase(parent_real)
    except (OSError, ValueError):
        return False


def _copy_file_exclusive(src_path: str, desired_dest: str) -> str:
    """既存ファイル／シンボリックリンクを上書きせずにコピーし、実際の保存先を返す。

    希望先が既に存在する場合は連番を付けた別名で新規作成する（O_EXCL）。
    """
    parent = os.path.dirname(desired_dest)
    if parent:
        os.makedirs(parent, exist_ok=True)
    stem, ext = os.path.splitext(desired_dest)
    for attempt in range(1000):
        dest = desired_dest if attempt == 0 else f"{stem}_{attempt}{ext}"
        try:
            fd = os.open(dest, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
        except FileExistsError:
            continue
        try:
            with os.fdopen(fd, "wb") as out_f, open(src_path, "rb") as in_f:
                shutil.copyfileobj(in_f, out_f, length=1024 * 1024)
                out_f.flush()
                os.fsync(out_f.fileno())
        except BaseException:
            with contextlib.suppress(OSError):
                os.remove(dest)
            raise
        with contextlib.suppress(OSError):
            shutil.copystat(src_path, dest)
        return dest
    raise OSError(f"退避先ファイルを作成できませんでした: {desired_dest}")


def _parse_bounded_int(value, default: int, minimum: int, maximum: int) -> int:
    """ASCII数字のみを受け付け、範囲内に丸めた int を返す（'²'.isdigit() 対策）"""
    text = str(value or "").strip()
    if not re.fullmatch(r"[0-9]+", text):
        return default
    try:
        return max(minimum, min(maximum, int(text)))
    except ValueError:
        return default


# アトミックコピー: 同一フォルダ内の一時ファイルへ書いて fsync してから
# os.replace で差し替える。途中終了・電源断でも宛先が中途半端な内容に
# ならないことが目的。一時ファイルを別ドライブに作ると replace が
# 原子性を失うため、必ず宛先と同じディレクトリに作ること。
def _copy_file_atomic(src_path: str, dest_path: str) -> None:
    """一時ファイル経由でコピーし、途中終了で復元先を切り詰めない"""
    parent = os.path.dirname(os.path.abspath(dest_path))
    os.makedirs(parent, exist_ok=True)
    tmp_path: str | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb", dir=parent, prefix=".mtr_restore_tmp_", delete=False
        ) as out_f:
            tmp_path = out_f.name
            with open(src_path, "rb") as in_f:
                shutil.copyfileobj(in_f, out_f, length=1024 * 1024)
            out_f.flush()
            os.fsync(out_f.fileno())
        with contextlib.suppress(OSError):
            shutil.copystat(src_path, tmp_path)
        os.replace(tmp_path, dest_path)
        tmp_path = None
    finally:
        if tmp_path and os.path.lexists(tmp_path):
            with contextlib.suppress(OSError):
                os.remove(tmp_path)


def _csv_safe_cell(value) -> str:
    """CSV数式インジェクション対策として危険な先頭文字へ ' を前置する"""
    text = "" if value is None else str(value)
    if text[:1] in ("=", "+", "-", "@", "\t", "\r"):
        return "'" + text
    return text


# Windows WM_DROPFILES constants & WNDPROC signature
_WM_DROPFILES = 0x0233
_GWL_WNDPROC = -4
_WNDPROC = (ctypes.WINFUNCTYPE if sys.platform == "win32" else ctypes.CFUNCTYPE)(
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

_NAMED_ENTITIES_FILENAME = "text_entities.json"

def resolve_named_entities_json_path(app_base_dir: str | None = None) -> str | None:
    """変換定義ファイルのパスを返す（存在しない場合は None）"""
    candidates: list[str] = []
    if app_base_dir:
        candidates.append(os.path.join(app_base_dir, _NAMED_ENTITIES_FILENAME))
    candidates.append(os.path.join(resolve_app_base_dir(), _NAMED_ENTITIES_FILENAME))
    script_dir = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
    candidates.append(os.path.join(script_dir, _NAMED_ENTITIES_FILENAME))

    seen: set[str] = set()
    for cand in candidates:
        norm = os.path.normpath(cand)
        key = os.path.normcase(os.path.abspath(norm))
        if key in seen:
            continue
        seen.add(key)
        if os.path.isfile(norm):
            return norm
    return None

def load_named_entity_map(app_base_dir: str | None = None) -> dict[str, str]:
    """変換定義ファイルから {character: entity} の変換マップを読み込む"""
    json_path = resolve_named_entities_json_path(app_base_dir)
    if not json_path:
        return {}
    try:
        if os.path.getsize(json_path) > _MAX_EXTERNAL_JSON_BYTES:
            return {}
        with open(json_path, "r", encoding="utf-8") as f:
            data = json.load(f)
    except Exception:
        return {}

    if not isinstance(data, dict):
        return {}
    raw_entities = data.get("entities")
    if not isinstance(raw_entities, list):
        return {}

    entity_map: dict[str, str] = {}
    for entry in raw_entities[:10000]:
        if not isinstance(entry, dict):
            continue
        ch = entry.get("character")
        ent = entry.get("entity")
        # 辞書経由で任意文字列が変換結果へ混入しないよう、実体参照の形式に限定する
        if (
            isinstance(ch, str)
            and len(ch) == 1
            and isinstance(ent, str)
            and _ENTITY_REFERENCE_PATTERN.match(ent.strip())
        ):
            # 先頭定義（または JSON 定義順）を優先保持
            if ch not in entity_map:
                entity_map[ch] = ent.strip()
    return entity_map

ENTITY_MODE_NUMERIC = "numeric"
ENTITY_MODE_NAMED = "named"
ENTITY_MODE_OPTIONS = [
    "文字実体参照（辞書収録外は数値文字参照を利用）",
    "数値文字参照",
]


def entity_mode_to_key(label_or_key: str | None) -> str:
    val = (label_or_key or "").strip()
    if val in (ENTITY_MODE_NUMERIC, ENTITY_MODE_NAMED):
        return val
    if val.startswith("数値文字参照"):
        return ENTITY_MODE_NUMERIC
    return ENTITY_MODE_NAMED


def entity_key_to_label(key: str | None) -> str:
    return (
        ENTITY_MODE_OPTIONS[1]
        if entity_mode_to_key(key) == ENTITY_MODE_NUMERIC
        else ENTITY_MODE_OPTIONS[0]
    )


def _parse_preset_regex_options(raw) -> dict | None:
    if isinstance(raw, dict):
        return raw
    if isinstance(raw, str) and raw.strip():
        try:
            parsed = json.loads(raw)
            return parsed if isinstance(parsed, dict) else None
        except (json.JSONDecodeError, ValueError):
            return None
    return None


def _score_japanese_decode(text: str, raw: bytes, enc: str) -> float:
    """CP932/EUC-JP自動判別のスコア。誤判定側に多い半角カナ等を減点する。"""
    score = 0.0
    for ch in text:
        code = ord(ch)
        if 0x3040 <= code <= 0x30FF or 0x4E00 <= code <= 0x9FFF:
            score += 2.0
        elif ch in "、。・「」『』（）ー":
            score += 1.0
        elif 0xFF61 <= code <= 0xFF9F:  # 半角カナ（誤判定で大量発生）
            score -= 3.0
        elif code == 0xFFFD or 0xE000 <= code <= 0xF8FF:
            score -= 10.0
        elif code < 0x20 and ch not in "\r\n\t":
            score -= 10.0
    try:
        if text.encode(enc) == raw:
            score += 5.0
    except (UnicodeEncodeError, LookupError):
        score -= 5.0
    return score


def _normalize_surrogate_pairs(text: str) -> str:
    """IME／絵文字パネル経由でサロゲートペアのまま入った補助面文字を1文字へ結合する。

    単独サロゲートはそのまま残す（勝手に消さない）。
    """
    if not text or not any(0xD800 <= ord(ch) <= 0xDFFF for ch in text):
        return text
    out: list[str] = []
    i = 0
    while i < len(text):
        code = ord(text[i])
        if 0xD800 <= code <= 0xDBFF and i + 1 < len(text):
            low = ord(text[i + 1])
            if 0xDC00 <= low <= 0xDFFF:
                out.append(chr(0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)))
                i += 2
                continue
        out.append(text[i])
        i += 1
    return "".join(out)


def _char_to_entity_reference(
    ch: str,
    named_map: dict[str, str] | None = None,
    prefer_named: bool = True,
) -> str:
    """prefer_named が True のときのみ文字実体参照を優先し、なければ数値文字参照へ変換"""
    if prefer_named and named_map and ch in named_map:
        return named_map[ch]
    return f"&#{ord(ch)};"


def convert_dependent_chars_to_entities(
    text: str,
    targets: list[str] | None = None,
    named_map: dict[str, str] | None = None,
    prefer_named: bool = True,
) -> str:
    """指定文字（または検出された機種依存文字）を文字実体参照または数値文字参照へ変換"""
    if not text:
        return text
    text = _normalize_surrogate_pairs(text)
    target_set = set(targets) if targets is not None else set(find_machine_dependent_chars(text))
    if not target_set:
        return text
    active_map = named_map if (prefer_named and named_map is not None) else (
        load_named_entity_map() if prefer_named else {}
    )
    return "".join(
        _char_to_entity_reference(ch, active_map, prefer_named=prefer_named)
        if ch in target_set
        else ch
        for ch in text
    )


def find_machine_dependent_chars(text: str) -> list[str]:
    """機種依存文字を重複なしで抽出"""
    if not text:
        return []
    text = _normalize_surrogate_pairs(text)
    found: list[str] = []
    seen: set[str] = set()
    for ch in text:
        if _is_dependent_or_non_cp932_char(ch) and ch not in seen:
            seen.add(ch)
            found.append(ch)
    return found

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
    # 本文はLF正規化済みのため、パターン中の \r\n / \r は改行(\n)として扱う
    pattern = ""
    i = 0
    while i < len(search_str):
        if search_str.startswith("\\r\\n", i):
            pattern += "\\n"
            i += 4
        elif search_str.startswith("\\r", i):
            pattern += "\\n"
            i += 2
        elif search_str.startswith("\\\\", i):
            pattern += "\\\\"
            i += 2
        else:
            pattern += search_str[i]
            i += 1
    try:
        compiled = re.compile(
            pattern,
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
                code_val = int(text[i + 2 : i + 6], 16)
                # 単独サロゲートは UTF-8 で書けず後段で落ちるため展開しない
                if 0xD800 <= code_val <= 0xDFFF:
                    out.append(text[i : i + 6])
                else:
                    out.append(chr(code_val))
                i += 6
            except ValueError:
                out.append("\\" + nxt)
                i += 2
        elif nxt == "U" and i + 9 < n:
            try:
                code_val = int(text[i + 2 : i + 10], 16)
                if code_val <= 0x10FFFF and not (0xD800 <= code_val <= 0xDFFF):
                    out.append(chr(code_val))
                else:
                    out.append(text[i : i + 10])
                i += 10
            except ValueError:
                out.append("\\" + nxt)
                i += 2
        else:
            out.append("\\" + nxt)
            i += 2
    return "".join(out)

_BACKREF_TOKEN_PATTERN = re.compile(r"\\(?:[1-9]\d*|g<[^>]+>)")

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

def _build_regex_sub_template(replace_str: str) -> str:
    """置換文字列を1パスで re.sub テンプレートへ変換する。

    \\\\ はリテラルのバックスラッシュ（\\2 と書けば後方参照にならず
    「\\2」という文字列が出る）、\\1 や \\g<name> は後方参照、
    \\n/\\t/\\xHH/\\uHHHH 等は実文字へ展開する。
    """
    escape_map = {
        "n": "\n", "r": "\r", "t": "\t", "a": "\a",
        "b": "\b", "f": "\f", "v": "\v",
    }
    out: list[str] = []
    i = 0
    n = len(replace_str)
    while i < n:
        ch = replace_str[i]
        if ch != "\\" or i + 1 >= n:
            out.append("\\\\" if ch == "\\" else ch)
            i += 1
            continue
        nxt = replace_str[i + 1]
        if nxt == "\\":
            out.append("\\\\")
            i += 2
        elif nxt in "123456789":
            j = i + 1
            while j < n and replace_str[j].isdigit():
                j += 1
            out.append("\\g<" + replace_str[i + 1 : j] + ">")
            i = j
        elif nxt == "g" and i + 2 < n and replace_str[i + 2] == "<":
            close_idx = replace_str.find(">", i + 3)
            if close_idx != -1:
                out.append(replace_str[i : close_idx + 1])
                i = close_idx + 1
            else:
                out.append("\\\\g")
                i += 2
        elif nxt in escape_map:
            out.append(escape_map[nxt])
            i += 2
        elif nxt == "x" and i + 3 < n:
            try:
                out.append(chr(int(replace_str[i + 2 : i + 4], 16)))
                i += 4
            except ValueError:
                out.append("\\\\x")
                i += 2
        elif nxt == "u" and i + 5 < n:
            try:
                code_val = int(replace_str[i + 2 : i + 6], 16)
                if 0xD800 <= code_val <= 0xDFFF:
                    out.append(replace_str[i : i + 6].replace("\\", "\\\\"))
                else:
                    out.append(chr(code_val))
                i += 6
            except ValueError:
                out.append("\\\\u")
                i += 2
        elif nxt == "U" and i + 9 < n:
            try:
                code_val = int(replace_str[i + 2 : i + 10], 16)
                if code_val <= 0x10FFFF and not (0xD800 <= code_val <= 0xDFFF):
                    out.append(chr(code_val))
                else:
                    out.append(replace_str[i : i + 10].replace("\\", "\\\\"))
                i += 10
            except ValueError:
                out.append("\\\\U")
                i += 2
        else:
            out.append("\\\\" + nxt)
            i += 2
    return "".join(out)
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
    norm_content = _normalize_surrogate_pairs(norm_content)
    norm_search = _normalize_surrogate_pairs(search_str).replace("\r\n", "\n").replace("\r", "\n")
    norm_replace = _normalize_surrogate_pairs(replace_str).replace("\r\n", "\n").replace("\r", "\n")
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
        # 全一致をリスト保持せず、subn の1パスで件数と置換結果を得る
        if use_replace_regex:
            expanded_repl = _build_regex_sub_template(norm_replace)
            try:
                replaced_text, match_count = pat.subn(expanded_repl, norm_content)
            except re.error as exc:
                return 0, norm_content, f"置換パターンの展開エラー: {exc}"
        else:
            # 置換後を通常文字列として扱う場合はバックスラッシュをエスケープしてリテラル化
            literal_repl = norm_replace.replace("\\", "\\\\")
            replaced_text, match_count = pat.subn(literal_repl, norm_content)
        if match_count <= 0:
            return 0, norm_content, None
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

def is_dir_writable(dir_path: str, create_if_missing: bool = False) -> bool:
    """指定ディレクトリに書き込み可能かテストする（設定ファイルとは別名の一時ファイルを即削除）"""
    if not dir_path:
        return False
    target_dir = os.path.normpath(dir_path)
    if not os.path.isdir(target_dir):
        if not create_if_missing:
            return False
        try:
            os.makedirs(target_dir, exist_ok=True)
        except OSError:
            return False

    # 事前に置かれたシンボリックリンクを辿って切り詰めないよう O_EXCL で作成する
    for attempt in range(5):
        test_name = (
            f".mtr_wtest_{os.getpid()}_{threading.get_ident()}_"
            f"{time.monotonic_ns()}_{attempt}.tmp"
        )
        test_file = os.path.join(target_dir, test_name)
        try:
            fd = os.open(test_file, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
        except FileExistsError:
            continue
        except OSError:
            return False
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                f.write("ok")
                f.flush()
                os.fsync(f.fileno())
            os.remove(test_file)
            return True
        except OSError:
            with contextlib.suppress(OSError):
                if os.path.lexists(test_file):
                    os.remove(test_file)
            return False
    return False


def is_restricted_write_location(app_base_dir: str) -> bool:
    """書き込みが制限されそうな設置場所か判定（事前にはフォルダを作成しない）"""
    if is_protected_install_dir(app_base_dir):
        return True
    if not is_dir_writable(app_base_dir, create_if_missing=False):
        return True
    prog_setting_dir = os.path.join(app_base_dir, _DEFAULT_SETTING_DIRNAME)
    if os.path.isdir(prog_setting_dir) and not is_dir_writable(
        prog_setting_dir, create_if_missing=False
    ):
        return True
    return False

_SYNTAX_PATTERN_CACHE: dict[str, re.Pattern | None] = {}

def _regex_looks_dangerous(pattern: str) -> bool:
    """ネストした量指定子など、指数的バックトラックを招きやすい形を検出する。"""
    if not isinstance(pattern, str):
        return False
    # ( ... +/* ... ) に量指定子が付く形、(.*)+ 等
    if re.search(r"\((?:[^()\\]|\\.)*[+*](?:[^()\\]|\\.)*\)\s*(?:[+*]|\{\d+,?\d*\})", pattern):
        return True
    if re.search(r"\(\.\*\)[+*]|\(\.\+\)[+*]", pattern):
        return True
    return False

def _compile_syntax_pattern(pattern: str):
    if pattern in _SYNTAX_PATTERN_CACHE:
        return _SYNTAX_PATTERN_CACHE[pattern]
    try:
        compiled = None if _regex_looks_dangerous(pattern) else re.compile(pattern)
    except (re.error, TypeError):
        compiled = None
    if len(_SYNTAX_PATTERN_CACHE) > 512:
        _SYNTAX_PATTERN_CACHE.clear()
    _SYNTAX_PATTERN_CACHE[pattern] = compiled
    return compiled

def load_merged_syntax_specs(ext_file_path: str | None) -> tuple[dict[str, dict], str | None]:
    """内蔵の10言語定義と外部JSON定義ファイルを統合して返す（重複・優先度競合を抑制）"""
    merged = copy.deepcopy(CUSTOM_SYNTAX_SPECS)
    raw_path = (ext_file_path or "").strip()
    if not raw_path:
        return merged, None

    if not os.path.isfile(raw_path):
        return merged, f"外部シンタックス定義ファイルが見つかりません:\n{raw_path}"

    try:
        if os.path.getsize(raw_path) > _MAX_EXTERNAL_JSON_BYTES:
            return merged, "外部シンタックス定義ファイルが大きすぎます（上限 8MB）。"
        with open(raw_path, "r", encoding="utf-8") as f:
            data = json.load(f)
    except Exception as exc:
        return merged, f"外部シンタックス定義ファイルの読み込みに失敗しました:\n{exc}"

    if not isinstance(data, dict):
        return merged, "外部シンタックス定義のルートはオブジェクト形式（辞書）である必要があります。"

    color_pattern = re.compile(r"^#(?:[0-9A-Fa-f]{3}|[0-9A-Fa-f]{6})$")
    name_pattern = re.compile(r"^[A-Za-z0-9_\-()\[\] .]{1,64}$")
    for lang_key, spec_val in list(data.items())[:64]:
        if not isinstance(lang_key, str) or not lang_key or len(lang_key) > 64:
            continue
        if not isinstance(spec_val, dict):
            continue
        rules_raw = spec_val.get("rules", [])
        if not isinstance(rules_raw, list):
            continue
        valid_rules: list[dict] = []
        seen_names: set[str] = set()
        for idx, rule in enumerate(rules_raw[:200]):
            if not isinstance(rule, dict):
                continue
            pat = rule.get("pattern")
            name = rule.get("name")
            if (
                not isinstance(pat, str)
                or not pat
                or len(pat) > 2000
                or not isinstance(name, str)
                or not name_pattern.match(name.strip())
            ):
                continue
            try:
                compiled_pat = re.compile(pat)
            except re.error:
                continue
            # group / 色指定が不正なルールは、使用側で例外にならないようここで捨てる
            grp = rule.get("group", 0)
            if isinstance(grp, bool) or not isinstance(grp, int):
                continue
            if grp < 0 or grp > compiled_pat.groups:
                continue
            cleaned_rule: dict = {
                "name": name.strip(),
                "pattern": pat,
                "group": grp,
            }
            for color_key in ("fg", "bg"):
                color_val = rule.get(color_key)
                if color_val is None:
                    continue
                if not isinstance(color_val, str) or not color_pattern.match(color_val):
                    cleaned_rule = {}
                    break
                cleaned_rule[color_key] = color_val
            if not cleaned_rule:
                continue
            if rule.get("bold"):
                cleaned_rule["bold"] = True
            base_name = cleaned_rule["name"]
            if base_name in seen_names:
                base_name = f"{base_name}_ext_{idx}"
            seen_names.add(base_name)
            cleaned_rule["name"] = base_name
            valid_rules.append(cleaned_rule)

        label = spec_val.get("label")
        if not isinstance(label, str) or not label.strip():
            label = lang_key.upper()
        label = label.strip()[:64]
        # 有効ルール0件で内蔵定義を空に上書きしない（新規言語も追加しない）
        if not valid_rules:
            continue

        _is_new_lang = lang_key not in merged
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
        # 設定画面での色分け・概要表示のため、外部由来であることを記録する
        merged[lang_key]["_external"] = True
        merged[lang_key]["_external_new"] = _is_new_lang
        merged[lang_key]["_external_rules"] = len(valid_rules)

    return merged, None


def syntax_specs_summary(specs: dict) -> str:
    """外部シンタックス定義の読み込み概要（言語・ルール数）を返す"""
    ext = [(k, v) for k, v in specs.items() if v.get("_external")]
    if not ext:
        return ""
    parts = []
    for key, spec in ext:
        kind = "追加" if spec.get("_external_new") else "上書き／追加"
        parts.append(f"{spec.get('label', key)}（{kind}・{spec.get('_external_rules', 0)}ルール）")
    total = sum(v.get("_external_rules", 0) for _, v in ext)
    return f"外部定義 {len(ext)}言語・合計{total}ルール:\n" + "\n".join(parts)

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
        # Win64 で HANDLE が 32bit に切り詰められないよう型を宣言する
        kernel32.CreateFileW.argtypes = [
            wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, ctypes.c_void_p,
            wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE,
        ]
        kernel32.CreateFileW.restype = wintypes.HANDLE
        kernel32.SetFileTime.argtypes = [
            wintypes.HANDLE,
            ctypes.POINTER(wintypes.FILETIME),
            ctypes.POINTER(wintypes.FILETIME),
            ctypes.POINTER(wintypes.FILETIME),
        ]
        kernel32.SetFileTime.restype = wintypes.BOOL
        kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
        kernel32.CloseHandle.restype = wintypes.BOOL
        handle = kernel32.CreateFileW(
            file_path,
            _FILE_WRITE_ATTRIBUTES,
            0,
            None,
            _OPEN_EXISTING,
            _FILE_FLAG_BACKUP_SEMANTICS,
            None,
        )
        if handle and handle != _INVALID_HANDLE_VALUE:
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
        user32 = ctypes.windll.user32
        user32.GetParent.argtypes = [wintypes.HWND]
        user32.GetParent.restype = wintypes.HWND
        hwnd = user32.GetParent(win.winfo_id())
        if not hwnd:
            hwnd = win.winfo_id()
        r = int(hex_color[1:3], 16)
        g = int(hex_color[3:5], 16)
        b = int(hex_color[5:7], 16)
        colorref = ctypes.c_int(r | (g << 8) | (b << 16))
        dwmapi = ctypes.windll.dwmapi
        dwmapi.DwmSetWindowAttribute.argtypes = [
            wintypes.HWND, wintypes.DWORD, ctypes.c_void_p, wintypes.DWORD,
        ]
        dwmapi.DwmSetWindowAttribute.restype = ctypes.c_long
        dwmapi.DwmSetWindowAttribute(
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
                    if count == 0xFFFFFFFF or count > 10000:
                        count = 0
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
                    # コールバック例外で残りの HDROP 解放が止まらないようにする
                    with contextlib.suppress(Exception):
                        on_drop_callback(dropped, kind)

        keepalive_entry: list = []

        def _restore_wndproc():
            old_p = prev_wndproc.get("ptr", 0)
            if old_p:
                prev_wndproc["ptr"] = 0
                with contextlib.suppress(Exception):
                    set_wndproc(hwnd, _GWL_WNDPROC, old_p)
            if keepalive_entry:
                with contextlib.suppress(ValueError):
                    keepalive_refs.remove(keepalive_entry[0])
                keepalive_entry.clear()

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

                res = call_wndproc(prev_wndproc["ptr"], h_wnd, msg, w_param, l_param)
                if msg == 0x0082:  # WM_NCDESTROY
                    _restore_wndproc()
                return res
            finally:
                pyapi.PyGILState_Release(gstate)

        widget.bind("<Destroy>", lambda _e: _restore_wndproc(), add="+")

        c_proc = _WNDPROC(_wnd_proc)
        old_proc = set_wndproc(hwnd, _GWL_WNDPROC, ctypes.cast(c_proc, ctypes.c_void_p).value or 0)
        if not old_proc:
            return False
        prev_wndproc["ptr"] = old_proc
        entry = (c_proc, pending_drops)
        keepalive_entry.append(entry)
        keepalive_refs.append(entry)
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
        if mgr == "grid" or (mgr == "" and not self.always_show):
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
            takefocus=1,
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
        self.bind("<FocusIn>", self._on_enter)
        self.bind("<FocusOut>", self._on_leave)
        self.bind("<space>", self._on_key_invoke)
        self.bind("<Return>", self._on_key_invoke)

    def _on_key_invoke(self, _event=None):
        if self.state == tk.NORMAL and callable(self.command):
            self.command()
        return "break"

    def set_state(self, state: str):
        self.state = state
        self.configure(cursor="hand2" if state == tk.NORMAL else "arrow")
        self._redraw()

    def set_text(self, text: str):
        self.text = text
        self._redraw()

    def set_variant(self, variant: str):
        palettes = {
            "primary": ("#2563eb", "#1d4ed8", "#1e40af", "#ffffff", "#2563eb"),
            "success": ("#059669", "#047857", "#065f46", "#ffffff", "#059669"),
            "subtle": ("#f1f5f9", "#e2e8f0", "#cbd5e1", "#334155", "#e2e8f0"),
            "secondary": ("#ffffff", "#f1f5f9", "#e2e8f0", "#1e293b", "#cbd5e1"),
        }
        bg, hover, press, fg, border = palettes.get(variant, palettes["secondary"])
        self.colors.update(
            {"bg": bg, "hover": hover, "press": press, "fg": fg, "border": border}
        )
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
            takefocus=1,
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
        self.bind("<FocusIn>", self._on_enter)
        self.bind("<FocusOut>", self._on_leave)
        self.bind("<space>", lambda _e: (self._on_click(_e), "break")[1])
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

        row_inner_w = min(max(min_width - 28, max_row_w), max(200, self.winfo_screenwidth() - 60))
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

        # 項目が多い場合は画面からはみ出さないよう最大高さでスクロールさせる
        est_h = 22 + sum(
            9 if it.get("type") == "separator" else 31 for it in items
        )
        max_h = max(200, min(460, self.winfo_screenheight() - 100))
        self._scroll_canvas = None
        self._wheel_bind_id = None
        if est_h > max_h:
            scroll_wrap = tk.Frame(self.card.inner, bg=bg_card)
            scroll_wrap.pack(fill=tk.BOTH, expand=True)
            self._scroll_canvas = tk.Canvas(
                scroll_wrap, bg=bg_card, highlightthickness=0, bd=0,
                width=row_inner_w + 10, height=max_h - 22,
            )
            scrollbar = ModernScrollbar(
                scroll_wrap, orient=tk.VERTICAL,
                command=self._scroll_canvas.yview,
                bg_track=bg_card, thickness=8, always_show=True,
            )
            self._scroll_canvas.config(yscrollcommand=scrollbar.set)
            scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
            self._scroll_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
            body = tk.Frame(self._scroll_canvas, bg=bg_card, padx=5, pady=5)
            self._scroll_canvas.create_window(
                (0, 0), window=body, anchor="nw", width=row_inner_w + 10
            )
            body.bind(
                "<Configure>",
                lambda _e: self._scroll_canvas.config(
                    scrollregion=self._scroll_canvas.bbox("all")
                ),
            )
            self._wheel_bind_id = self.bind_all(
                "<MouseWheel>",
                lambda e: self._scroll_canvas.yview_scroll(
                    -1 if e.delta > 0 else 1, "units"
                ),
                add="+",
            )
        else:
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

        if self._scroll_canvas is not None:
            offset = 0
            for it in items:
                if it.get("selected"):
                    break
                offset += 9 if it.get("type") == "separator" else 31
            else:
                offset = 0
            if offset and total_h > 0:
                self.update_idletasks()
                self._scroll_canvas.yview_moveto(max(0.0, min(1.0, offset / total_h)))
        display_h = min(total_h, max_h)
        display_w = menu_w + (14 if self._scroll_canvas is not None else 0)
        self.card.configure(width=display_w, height=display_h)
        self.geometry(f"{display_w}x{display_h}")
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
                fg = item.get("fg") or self.text_fg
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
            if itype == "checkbutton" and var is not None:
                var.set(not var.get())
            cb = cmd
            ModernPopupMenu.close_all_active()
            if callable(cb):
                self.master.after(10, cb)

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
        if self._sub_after_id is not None:
            with contextlib.suppress(tk.TclError):
                self.after_cancel(self._sub_after_id)
            self._sub_after_id = None
        if self.child_submenu is not None:
            sub = self.child_submenu
            self.child_submenu = None
            sub.close()

    def contains_widget(self, widget: tk.Misc | None) -> bool:
        if widget is None:
            return False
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
        self.bind("<Escape>", lambda _e: ModernPopupMenu.close_all_active())

    def _install_global_click_handler(self):
        root_win = self.winfo_toplevel().master or self.winfo_toplevel()
        if getattr(root_win, "_mtr_popup_click_bound", False):
            return
        root_win._mtr_popup_click_bound = True

        def on_any_click(event):
            active = ModernPopupMenu._active_root_menu
            if active is None or active._closed:
                return
            if (
                active._open_serial is not None
                and getattr(event, "serial", None) == active._open_serial
            ):
                return
            if active.contains_widget(event.widget):
                return
            ModernPopupMenu.close_all_active()

        for seq in ("<ButtonPress-1>", "<ButtonPress-2>", "<ButtonPress-3>"):
            root_win.bind_all(seq, on_any_click, add="+")

    @classmethod
    def close_all_active(cls):
        active = cls._active_root_menu
        cls._active_root_menu = None
        if active is not None and not active._closed:
            active.close()

    def close(self):
        if self._closed:
            return
        self._closed = True
        if getattr(self, "_wheel_bind_id", None):
            with contextlib.suppress(tk.TclError):
                self.unbind_all("<MouseWheel>", self._wheel_bind_id)
            self._wheel_bind_id = None
        self._close_child_submenu()
        if ModernPopupMenu._active_root_menu is self:
            ModernPopupMenu._active_root_menu = None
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
        prev_popup = self.active_popup
        self.active_popup = None
        self.active_index = None
        if prev_popup is not None:
            prev_popup.close()
        ModernPopupMenu.close_all_active()

        btn, _, items = self.buttons[idx]
        self.active_index = idx
        self._draw_tab(idx, hovered=False, active=True)

        x = btn.winfo_rootx()
        y = btn.winfo_rooty() + btn.winfo_height() + 4

        popup = ModernPopupMenu(
            self.root,
            items=items,
            on_close=lambda idx_open=idx, p_ref=None: self._on_popup_closed(idx_open, p_ref),
            bg_outer=self.popup_bg_outer,
        )
        popup.on_close = lambda idx_open=idx, p_ref=popup: self._on_popup_closed(idx_open, p_ref)
        self.active_popup = popup
        serial = getattr(event, "serial", None) if event is not None else None
        popup.show_at(x, y, event_serial=serial)

    def _on_popup_closed(self, closed_idx: int | None = None, closed_popup: "ModernPopupMenu | None" = None):
        if closed_popup is not None and self.active_popup is not None and self.active_popup is not closed_popup:
            if closed_idx is not None and closed_idx != self.active_index:
                self._draw_tab(closed_idx, hovered=False, active=False)
            return
        prev = self.active_index
        self.active_popup = None
        self.active_index = None
        if prev is not None:
            self._draw_tab(prev, hovered=False, active=False)
        elif closed_idx is not None:
            self._draw_tab(closed_idx, hovered=False, active=False)

    def close_popup(self):
        popup = self.active_popup
        self.active_popup = None
        self.active_index = None
        if popup is not None:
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
        self.highlighted_values: set[str] = set()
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

    def set_values(self, values: list[str], highlighted=None):
        self.values = list(values)
        if highlighted is not None:
            self.highlighted_values = set(highlighted)
        if self.values and self.variable.get() not in self.values:
            self.variable.set(self.values[0])
        self._render_text()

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
        separator_added = False
        for val in self.values:
            is_highlighted = val in self.highlighted_values
            if is_highlighted and not separator_added and items:
                items.append({"type": "separator"})
                separator_added = True
            item = {
                "label": ("● " + val) if is_highlighted else val,
                "selected": (val == current_val),
                "command": lambda v=val: self._select_value(v),
            }
            if is_highlighted:
                item["fg"] = "#2563eb"
            items.append(item)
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
        checkbox_text: str | None = None,
    ):
        top_parent = parent.winfo_toplevel()
        super().__init__(top_parent)
        self.withdraw()
        self.title(title)
        self.resizable(False, False)
        self.configure(bg="#ffffff")
        self.transient(top_parent)
        apply_titlebar_color(self, "#ffffff")

        self._prev_grab_holder: tk.Misc | None = None
        try:
            self._prev_grab_holder = top_parent.grab_current()
        except tk.TclError:
            self._prev_grab_holder = None

        self.result = False
        self.closed_by_x = False
        self.checkbox_var = tk.BooleanVar(value=False)
        self._checkbox_widget = None
        self.result_checkbox = False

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
        if kind == "warning":
            badge.create_polygon(
                18, 5, 32, 30, 4, 30,
                fill="#f59e0b", outline="#d97706", width=1, joinstyle=tk.ROUND,
            )
            badge.create_text(
                18, 21, text="!", fill="#ffffff",
                font=("Meiryo UI", 13, "bold"),
            )
        elif kind == "error":
            badge.create_polygon(
                18, 4, 32, 12, 32, 26, 18, 33, 4, 26, 4, 12,
                fill="#dc2626", outline="#b91c1c", width=1,
            )
            badge.create_text(
                18, 19, text="×", fill="#ffffff",
                font=("Meiryo UI", 13, "bold"),
            )
        else:
            badge.create_text(
                18, 18, text=symbol, fill=badge_fg,
                font=("Meiryo UI", 13, "bold"),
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

        if checkbox_text:
            chk_row = tk.Frame(outer, bg="#ffffff")
            chk_row.pack(fill=tk.X, pady=(14, 0))
            self._checkbox_widget = ModernCheckbutton(
                chk_row,
                text=checkbox_text,
                variable=self.checkbox_var,
                bg_outer="#ffffff",
                font=("Meiryo UI", 9),
                width=min(wraplength + 60, len(checkbox_text) * 13 + 44),
            )
            self._checkbox_widget.pack(anchor="w", fill=tk.X)

        btn_row = tk.Frame(outer, bg="#ffffff")
        btn_row.pack(fill=tk.X, pady=(18, 0))

        cancel_btn_w = max(88, min(176, len(cancel_text or "") * 10 + 28))
        confirm_btn_w = max(88, min(176, len(confirm_text or "") * 10 + 28))

        self._cancel_btn = None
        if cancel_text:
            self._cancel_btn = RoundedButton(
                btn_row,
                text=cancel_text,
                command=self._on_cancel,
                bg_outer="#ffffff",
                variant="secondary",
                width=cancel_btn_w,
                height=30,
                radius=8,
            )
            self._cancel_btn.pack(side=tk.RIGHT, padx=(8, 0))

        self._confirm_btn = RoundedButton(
            btn_row,
            text=confirm_text,
            command=self._on_confirm,
            bg_outer="#ffffff",
            variant=confirm_variant,
            width=confirm_btn_w,
            height=30,
            radius=8,
            font=("Meiryo UI", 9, "bold"),
        )
        self._confirm_btn.pack(side=tk.RIGHT)

        def _activate_focused(_e=None):
            focused = self.focus_get()
            if getattr(self, "_checkbox_widget", None) is not None and focused is self._checkbox_widget:
                self.checkbox_var.set(not self.checkbox_var.get())
            elif self._cancel_btn is not None and focused is self._cancel_btn:
                self._on_cancel()
            else:
                self._on_confirm()
            return "break"

        def _move_button_focus(_e=None, reverse=False):
            cycle = [self._confirm_btn]
            if self._cancel_btn is not None:
                cycle.append(self._cancel_btn)
            if getattr(self, "_checkbox_widget", None) is not None:
                cycle.append(self._checkbox_widget)
            focused = self.focus_get()
            idx = cycle.index(focused) if focused in cycle else 0
            target = cycle[(idx - 1) % len(cycle)] if reverse else cycle[(idx + 1) % len(cycle)]
            with contextlib.suppress(tk.TclError):
                target.focus_set()
            return "break"

        self.bind("<Return>", _activate_focused)
        self.bind("<KP_Enter>", _activate_focused)
        self.bind("<Left>", _move_button_focus)
        self.bind("<Right>", _move_button_focus)
        self.bind("<Tab>", _move_button_focus)
        self.bind("<Shift-Tab>", lambda e: _move_button_focus(e, reverse=True))
        self.bind("<Escape>", lambda _e: self._on_close_x() if cancel_text else self._on_confirm())
        self.protocol("WM_DELETE_WINDOW", self._on_close_x)
        self.bind("<Destroy>", self._restore_parent_grab, add="+")

        self.update_idletasks()
        px = top_parent.winfo_rootx() + (top_parent.winfo_width() - self.winfo_reqwidth()) // 2
        py = top_parent.winfo_rooty() + (top_parent.winfo_height() - self.winfo_reqheight()) // 2
        self.geometry(f"+{max(20, px)}+{max(20, py)}")
        self.deiconify()
        self.lift()
        with contextlib.suppress(tk.TclError):
            self.grab_set()
        with contextlib.suppress(tk.TclError):
            self._confirm_btn.focus_set()

    def _restore_parent_grab(self, event=None):
        if event is not None and event.widget is not self:
            return
        holder = self._prev_grab_holder
        if holder is not None:
            try:
                if holder.winfo_exists():
                    holder.grab_set()
                    holder.lift()
                    holder.focus_set()
            except tk.TclError:
                pass

    def _on_confirm(self):
        self.closed_by_x = False
        self.result = True
        self.result_checkbox = bool(self.checkbox_var.get())
        self.destroy()

    def _on_cancel(self):
        self.closed_by_x = False
        self.result = False
        self.result_checkbox = bool(self.checkbox_var.get())
        self.destroy()

    def _on_close_x(self):
        self.closed_by_x = True
        self.result = False
        self.result_checkbox = False
        self.destroy()

    @classmethod
    def show_info(cls, parent: tk.Misc, title: str, message: str, wraplength: int = 460):
        host = parent.winfo_toplevel()
        dlg = cls(
            host,
            title,
            message,
            kind="info",
            confirm_text="OK",
            confirm_variant="primary",
            wraplength=wraplength,
        )
        host.wait_window(dlg)

    @classmethod
    def show_success(cls, parent: tk.Misc, title: str, message: str):
        host = parent.winfo_toplevel()
        dlg = cls(
            host, title, message, kind="success", confirm_text="OK", confirm_variant="success"
        )
        host.wait_window(dlg)

    @classmethod
    def show_warning(cls, parent: tk.Misc, title: str, message: str):
        host = parent.winfo_toplevel()
        dlg = cls(
            host, title, message,
            kind="error" if "エラー" in title else "warning",
            confirm_text="OK", confirm_variant="primary",
        )
        host.wait_window(dlg)

    @classmethod
    def show_error(cls, parent: tk.Misc, title: str, message: str):
        host = parent.winfo_toplevel()
        dlg = cls(
            host, title, message, kind="error", confirm_text="OK", confirm_variant="primary"
        )
        host.wait_window(dlg)

    @classmethod
    def ask_yes_no(
        cls,
        parent: tk.Misc,
        title: str,
        message: str,
        confirm_text: str = "はい",
        cancel_text: str = "いいえ",
        variant: str = "primary",
        kind: str = "question",
    ) -> bool:
        host = parent.winfo_toplevel()
        dlg = cls(
            host,
            title,
            message,
            kind=kind,
            confirm_text=confirm_text,
            cancel_text=cancel_text,
            confirm_variant=variant,
        )
        host.wait_window(dlg)
        return dlg.result

    @classmethod
    def ask_yes_no_ex(cls, parent, title, message, confirm_text="はい",
                      cancel_text="いいえ", variant="primary", kind="question"):
        """(結果, ×/Escで閉じたか) を返す。×は状態を変えない判断に使う。"""
        host = parent.winfo_toplevel()
        dlg = cls(host, title, message, kind=kind, confirm_text=confirm_text,
                  cancel_text=cancel_text, confirm_variant=variant)
        host.wait_window(dlg)
        return dlg.result, dlg.closed_by_x

    @classmethod
    def ask_yes_no_with_checkbox(
        cls,
        parent: tk.Misc,
        title: str,
        message: str,
        confirm_text: str = "はい",
        cancel_text: str = "いいえ",
        variant: str = "primary",
        kind: str = "question",
        checkbox_text: str = "以降表示しない",
    ) -> tuple[bool, bool]:
        """(選択結果, チェックボックスの状態) を返す確認ダイアログ"""
        host = parent.winfo_toplevel()
        dlg = cls(
            host,
            title,
            message,
            kind=kind,
            confirm_text=confirm_text,
            cancel_text=cancel_text,
            confirm_variant=variant,
            checkbox_text=checkbox_text,
        )
        host.wait_window(dlg)
        return dlg.result, dlg.result_checkbox


class StorageStore:
    """JSONキャッシュ・SQLite・メモリフォールバックを一元管理するストア層"""

    def __init__(self, initial_format: str = "db", initial_path: str = ""):
        self.consent_granted: bool = False
        self.storage_format: str = "json" if "json" in (initial_format or "").lower() else "db"
        self.storage_path: str = initial_path
        self.corrupted_json: bool = False
        self._json_cache: dict | None = None
        self._json_cache_path: str = ""
        self._json_cache_mtime_ns: tuple | None = None
        self._mem_settings: dict[str, str] = {}
        self._mem_history: dict[str, list[tuple[str, float]]] = {}
        self._mem_presets: dict[str, dict] = {}

    def invalidate_json_cache(self):
        self._json_cache = None
        self._json_cache_path = ""
        self._json_cache_mtime_ns = None

    def set_target(self, fmt: str, filepath: str, consent: bool | None = None):
        self.storage_format = "json" if "json" in (fmt or "").lower() else "db"
        self.storage_path = filepath
        if consent is not None:
            self.consent_granted = bool(consent)
        self.invalidate_json_cache()

    def load_snapshot_to_memory(self, snapshot: dict | None):
        if not isinstance(snapshot, dict):
            return
        raw_settings = snapshot.get("settings")
        if isinstance(raw_settings, dict):
            self._mem_settings = {str(k): str(v) for k, v in raw_settings.items()}
        raw_history = snapshot.get("history")
        if isinstance(raw_history, dict):
            restored_hist: dict[str, list[tuple[str, float]]] = {}
            for cat, entries in raw_history.items():
                if not isinstance(entries, list):
                    continue
                cat_rows: list[tuple[str, float]] = []
                for ent in entries:
                    if isinstance(ent, dict):
                        item_val = str(ent.get("item", ""))
                        ts_val = _safe_float(ent.get("updated_at"), 0.0) or 0.0
                    elif isinstance(ent, (list, tuple)) and len(ent) >= 2:
                        item_val = str(ent[0])
                        ts_val = _safe_float(ent[1], 0.0) or 0.0
                    else:
                        continue
                    if item_val:
                        cat_rows.append((item_val, ts_val))
                cat_rows.sort(key=lambda r: r[1], reverse=True)
                restored_hist[str(cat)] = cat_rows
            self._mem_history = restored_hist
        raw_presets = snapshot.get("presets")
        if isinstance(raw_presets, dict):
            restored_presets: dict[str, dict] = {}
            now_fallback = datetime.datetime.now().timestamp()
            for name, p_ent in raw_presets.items():
                if not isinstance(p_ent, dict):
                    continue
                restored_presets[str(name)] = {
                    "before_text": str(p_ent.get("before_text", "")),
                    "after_text": str(p_ent.get("after_text", "")),
                    "regex_options": str(p_ent.get("regex_options", "")),
                    "preserve_dates": str(p_ent.get("preserve_dates", "0")),
                    "preserve_mtime": str(p_ent.get("preserve_mtime", "0")),
                    "preserve_ctime": str(p_ent.get("preserve_ctime", "0")),
                    "preserve_atime": str(p_ent.get("preserve_atime", "0")),
                    "updated_at": _safe_float(p_ent.get("updated_at"), now_fallback) or now_fallback,
                }
            self._mem_presets = restored_presets

    @staticmethod
    def _normalize_json_store(data: dict) -> dict:
        """JSONストアのネスト構造・型を正規化し、不正エントリを除外する"""
        settings_raw = data.get("settings")
        settings = (
            {str(k): str(v) for k, v in settings_raw.items() if v is not None}
            if isinstance(settings_raw, dict)
            else {}
        )
        history: dict[str, list[dict]] = {}
        history_raw = data.get("history")
        if isinstance(history_raw, dict):
            for cat, entries in history_raw.items():
                if not isinstance(entries, list):
                    continue
                rows = [
                    {
                        "item": str(ent.get("item", "")),
                        "updated_at": _safe_float(ent.get("updated_at"), 0.0),
                    }
                    for ent in entries
                    if isinstance(ent, dict) and ent.get("item") is not None
                ]
                history[str(cat)] = rows
        presets: dict[str, dict] = {}
        presets_raw = data.get("presets")
        if isinstance(presets_raw, dict):
            for name, p_ent in presets_raw.items():
                if not isinstance(p_ent, dict):
                    continue
                presets[str(name)] = {
                    "before_text": str(p_ent.get("before_text", "")),
                    "after_text": str(p_ent.get("after_text", "")),
                    "regex_options": str(p_ent.get("regex_options", "")),
                    "preserve_dates": str(p_ent.get("preserve_dates", "0")),
                    "preserve_mtime": str(p_ent.get("preserve_mtime", "0")),
                    "preserve_ctime": str(p_ent.get("preserve_ctime", "0")),
                    "preserve_atime": str(p_ent.get("preserve_atime", "0")),
                    "updated_at": _safe_float(p_ent.get("updated_at"), 0.0),
                }
        return {"settings": settings, "history": history, "presets": presets}

    def read_json_cached(self, filepath: str | None = None) -> tuple[dict, bool]:
        target = os.path.normpath(filepath or self.storage_path)
        if not os.path.isfile(target):
            return {"settings": {}, "history": {}, "presets": {}}, False
        try:
            st = os.stat(target)
            # mtime だけでは同一時刻の外部編集を見逃すためサイズ・inode も含める
            cache_key = (st.st_mtime_ns, st.st_size, getattr(st, "st_ino", 0))
            if st.st_size > _MAX_JSON_STORE_BYTES:
                return {"settings": {}, "history": {}, "presets": {}}, True
        except OSError:
            cache_key = None
        norm_target = os.path.normcase(os.path.abspath(target))
        if (
            self._json_cache is not None
            and self._json_cache_path == norm_target
            and cache_key is not None
            and self._json_cache_mtime_ns == cache_key
        ):
            # 呼び出し側の書き換えでキャッシュが汚染されないよう複製を返す
            return copy.deepcopy(self._json_cache), False
        try:
            with open(target, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                normalized = self._normalize_json_store(data)
                self.corrupted_json = False
                self._json_cache = copy.deepcopy(normalized)
                self._json_cache_path = norm_target
                self._json_cache_mtime_ns = cache_key
                return normalized, False
        except Exception:
            pass
        return {"settings": {}, "history": {}, "presets": {}}, True

    # JSONストアも同じ理由で一時ファイル＋fsync＋os.replace。
    # 直接上書きすると書き込み中のクラッシュで設定全体が破損するため、
    # 保存経路を追加するときもこのメソッドを経由すること。
    def write_json_atomic(self, payload: dict, filepath: str | None = None) -> None:
        target = os.path.normpath(filepath or self.storage_path)
        parent = os.path.dirname(target) or "."
        os.makedirs(parent, exist_ok=True)
        # 一時ファイルへ書いて fsync 後に os.replace する（途中終了で切り詰めない。
        # 対象がシンボリックリンクの場合もリンク先ではなくリンク自体を置き換える）
        tmp_path: str | None = None
        try:
            with tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                dir=parent,
                prefix=".mtr_json_tmp_",
                suffix=".tmp",
                delete=False,
            ) as f:
                tmp_path = f.name
                json.dump(payload, f, ensure_ascii=False, indent=2)
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp_path, target)
            tmp_path = None
        finally:
            if tmp_path and os.path.lexists(tmp_path):
                with contextlib.suppress(OSError):
                    os.remove(tmp_path)
        norm_target = os.path.normcase(os.path.abspath(target))
        try:
            st = os.stat(target)
            cache_key = (st.st_mtime_ns, st.st_size, getattr(st, "st_ino", 0))
        except OSError:
            cache_key = None
        self._json_cache = copy.deepcopy(payload)
        self._json_cache_path = norm_target
        self._json_cache_mtime_ns = cache_key
        self.corrupted_json = False


class LectureSessionController:
    """レクチャーモードの練習用ディレクトリ・バックアップ・画面リセットを管理"""

    def __init__(self, app: "MultiTextReplacerApp"):
        self.app = app
        self.temp_dir: str | None = None
        self.backup_dir: str | None = None
        self.created_backup_dirs: list[str] = []
        self.prev_backup_dir: str | None = None
        self.prev_backup_enabled: bool | None = None
        self.preset_name: str = "レクチャー練習プリセット"
        self.search_sample: str = "旧ブランド名"
        self.replace_sample: str = "新ブランド名（レクチャー置換済）"

    def prepare_workspace(self) -> tuple[str, str]:
        self.cleanup_all()
        base_tmp = tempfile.mkdtemp(prefix="mtr_demo_")
        self.temp_dir = base_tmp
        sample_dir = os.path.join(base_tmp, "sample_site")
        demo_bk_dir = os.path.join(base_tmp, "demo_backups")
        self.backup_dir = demo_bk_dir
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

        self.prev_backup_dir = self.app.backup_dir_path
        self.prev_backup_enabled = self.app.backup_enabled
        self.app.backup_dir_path = demo_bk_dir
        self.app.backup_enabled = True
        return sample_dir, demo_bk_dir

    def ensure_backup_generation(self, sample_dir: str, demo_bk_dir: str) -> str:
        os.makedirs(demo_bk_dir, exist_ok=True)
        existing = [
            os.path.join(demo_bk_dir, d)
            for d in os.listdir(demo_bk_dir)
            if self.app._is_backup_managed_folder_name(d)
            and os.path.isdir(os.path.join(demo_bk_dir, d))
        ]
        if existing:
            existing.sort(key=lambda p: (os.path.getmtime(p), os.path.basename(p)), reverse=True)
            return existing[0]

        run_name = f"{_BACKUP_FOLDER_PREFIX}demo_step"
        backed_records: list[dict] = []
        for rel_p in ["index.html", os.path.join("pages", "about.html")]:
            fp = os.path.join(sample_dir, rel_p)
            if not os.path.isfile(fp):
                continue
            bk_dest = os.path.join(demo_bk_dir, run_name, rel_p)
            os.makedirs(os.path.dirname(bk_dest), exist_ok=True)
            with open(fp, "r", encoding="utf-8", newline="") as rf:
                cur_txt = rf.read()
            orig_txt = cur_txt.replace(self.replace_sample, self.search_sample)
            with open(bk_dest, "w", encoding="utf-8", newline="\n") as bf:
                bf.write(orig_txt)
            backed_records.append(
                {"rel_path": rel_p, "full_path": fp, "count": max(1, orig_txt.count(self.search_sample))}
            )

        if backed_records:
            self.app._write_backup_metadata(
                run_folder_name=run_name,
                search_root=sample_dir,
                search_str=self.search_sample,
                replace_str=self.replace_sample,
                backed_up_records=backed_records,
                stopped=False,
                memo="レクチャーモード練習バックアップ",
                backup_root_override=demo_bk_dir,
                filter_text="*.html",
                exclude_text="node_modules;.git",
                encoding_text="自動判別",
                newline_text="変更しない",
                date_summary=self.app._get_date_mode_summary(),
            )
        gen_path = os.path.join(demo_bk_dir, run_name)
        if gen_path not in self.created_backup_dirs:
            self.created_backup_dirs.append(gen_path)
        return gen_path

    def cleanup_backups(self):
        tracked = list(self.created_backup_dirs)
        if self.backup_dir:
            tracked.append(self.backup_dir)
        seen: set[str] = set()
        for t_path in tracked:
            if not t_path:
                continue
            norm_t = os.path.normcase(os.path.abspath(t_path))
            if norm_t in seen:
                continue
            seen.add(norm_t)
            if os.path.exists(t_path):
                self.app._remove_readonly_and_rmtree(t_path)
        # 名前一致による無差別な再帰削除はせず、自分が作成を記録した
        # ディレクトリだけを削除する（temp_dir 自体は cleanup_all で削除）
        self.created_backup_dirs = []

    def cleanup_all(self):
        self.cleanup_backups()
        if self.prev_backup_dir is not None:
            self.app.backup_dir_path = self.prev_backup_dir
            self.prev_backup_dir = None
        if self.prev_backup_enabled is not None:
            self.app.backup_enabled = self.prev_backup_enabled
            self.prev_backup_enabled = None
        if self.temp_dir and os.path.isdir(self.temp_dir):
            self.app._remove_readonly_and_rmtree(self.temp_dir)
        self.temp_dir = None
        self.backup_dir = None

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

    ENCODING_OPTIONS = ["自動判別", "UTF-8", "UTF-8 (BOM付)", "Shift_JIS (CP932)", "EUC-JP", "UTF-16"]
    NEWLINE_OPTIONS = ["変更しない", "CRLF (Windows)", "LF (Unix/Mac)", "CR (旧Mac)"]
    ZERO_ROW_OPTIONS = ["未変更として残す", "一覧から除外する"]
    STORAGE_FORMAT_OPTIONS = ["DB(SQLite)", "JSON"]
    WEB_FILTER_PRESETS = [
        "*.html;*.htm;*.css;*.js;*.ts;*.json",
        "*.html;*.htm;*.css;*.js",
        "*.html;*.php;*.css;*.js",
        "*.json;*.xml;*.svg;*.txt",
        "*.txt;*.csv;*.md",
        "*.txt;*.md;*.csv;*.log",
        "*.py;*.c;*.cpp;*.h;*.java;*.cs;*.go;*.rs;*.rb;*.php",
        "*.html;*.htm;*.css;*.js;*.ts;*.json;*.xml;*.svg;*.php",
        "*",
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
    DEFAULT_RIGHT_PANED_SASH = "360"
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
    DEFAULT_ENTITY_CONVERT_MODE = ENTITY_MODE_NUMERIC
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

        wants_demo, closed_x = ModernDialog.ask_yes_no_ex(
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
        if closed_x:
            return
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
        # アイコン設定後に表示する（初期ダイアログで止まっても画面が出るように）
        with contextlib.suppress(tk.TclError):
            self.root.deiconify()

        self.uses_user_settings_dir = is_restricted_write_location(self.app_base_dir)
        self.default_settings_dir = (
            get_user_settings_dir()
            if self.uses_user_settings_dir
            else os.path.normpath(os.path.join(self.app_base_dir, _DEFAULT_SETTING_DIRNAME))
        )
        self.storage_locator_path = self._resolve_preferred_locator_path()

        self.is_first_run = False
        self.custom_storage_path = self.DEFAULT_CUSTOM_STORAGE_PATH
        init_file = self._default_file_for_format(self.DEFAULT_STORAGE_FORMAT)
        self.store = StorageStore(initial_format=self.DEFAULT_STORAGE_FORMAT, initial_path=init_file)
        self.lecture = LectureSessionController(self)

        self._is_loading_ui = True
        self._text_save_after_id: str | None = None
        self._layout_save_after_id: str | None = None
        self._highlight_after_ids: dict[str, str] = {}
        self._is_dragging_selection = False
        self._pending_decorations: set[tuple[str, tk.Text]] = set()
        self._last_glyph_spans: dict[int, tuple] = {}
        self._last_syntax_spans: dict[int, tuple] = {}
        self._last_editable_widget: tk.Misc | None = None
        self._is_syncing_scroll = False
        self._last_tree_width: int | None = None
        self._dnd_wndprocs: list = []
        self._migrated_bak_paths: list[str] = []

        self.stop_event = threading.Event()
        self._sequential_rules_active = False
        self.is_running = False
        self._ui_thread_id = threading.get_ident()
        self._ui_callback_queue: queue.Queue = queue.Queue()
        self._worker_thread: threading.Thread | None = None
        self._exec_confirmed_key: tuple | None = None
        self._demo_prev_preset: dict | None = None
        self._editor_prev_content: dict[str, str] = {}
        self._search_snapshot: dict | None = None
        self._item_path_index: dict[str, str] = {}
        self._active_wait_close = None
        self._active_wait_label = None
        self._bulk_appending = False
        self._entity_declined_texts: set[str] = set()
        self._editor_input_after_ids: dict[str, str] = {}
        self._editor_input_suppress = 0
        self.root.after(50, self._poll_ui_callback_queue)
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
        self.backup_dir_prompt_dismissed = False
        self.backup_max_gens = int(self.DEFAULT_BACKUP_MAX_GENS)
        self.beginner_mode = self.DEFAULT_BEGINNER_MODE == "1"
        self.beginner_simple_mode = False
        self.beginner_hidden_items = {"filter", "exclude", "encoding", "newline", "dates"}
        self.demo_completed_once = self.DEFAULT_DEMO_COMPLETED_ONCE == "1"
        self.syntax_highlight_enabled = False
        self.syntax_language = self.DEFAULT_SYNTAX_LANG
        self.syntax_ext_file_path = self.DEFAULT_SYNTAX_EXT_PATH
        self.active_syntax_specs: dict[str, dict] = copy.deepcopy(CUSTOM_SYNTAX_SPECS)
        self.special_glyph_enabled = True
        self.entity_convert_enabled = False
        self.entity_convert_mode = self.DEFAULT_ENTITY_CONVERT_MODE
        self.entity_prompt_dismissed = False
        self.entity_prompt_choice = True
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
        self.named_entities_json_path = resolve_named_entities_json_path(self.app_base_dir)
        self.named_entity_map: dict[str, str] = (
            load_named_entity_map(self.app_base_dir) if self.named_entities_json_path else {}
        )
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
        self._apply_beginner_simple_mode()
        self.root.after(400, self._warn_entity_risk_if_enabled)
        self._reset_editor_input_snapshots()
        self.root.after(700, self._poll_editor_input)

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

    @property
    def storage_consent_granted(self) -> bool:
        return self.store.consent_granted

    @storage_consent_granted.setter
    def storage_consent_granted(self, value: bool):
        self.store.consent_granted = bool(value)

    @property
    def storage_format(self) -> str:
        return self.store.storage_format

    @storage_format.setter
    def storage_format(self, value: str):
        self.store.storage_format = self._normalize_storage_format(value)

    @property
    def storage_path(self) -> str:
        return self.store.storage_path

    @storage_path.setter
    def storage_path(self, value: str):
        self.store.storage_path = value

    @property
    def _json_store_corrupted(self) -> bool:
        return self.store.corrupted_json

    @_json_store_corrupted.setter
    def _json_store_corrupted(self, value: bool):
        self.store.corrupted_json = bool(value)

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
        if mode_key in (REGEX_MODE_SEARCH_ONLY, REGEX_MODE_BOTH):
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
        if _regex_looks_dangerous(norm_search):
            if not ModernDialog.ask_yes_no(
                self.root, "正規表現の警告",
                "この正規表現はネストした量指定子を含み、対象によっては\n"
                "処理が長時間止まるおそれがあります（キャンセルも効かない場合があります）。\n\n"
                "このまま実行しますか？",
                confirm_text="実行する", cancel_text="中止する", kind="warning",
            ):
                return None, "危険な正規表現のため中止しました。"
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

    # スレッド境界: Tk はメインスレッド以外から触ると不安定になるため、
    # ワーカーは UI を直接操作せず、このキューへコールバックを積むだけにする。
    # メインスレッドが after(50) で定期的に取り出して実行する。
    # ワーカー側で widget のメソッドや Variable.set を直接呼ばないこと。
    def _poll_ui_callback_queue(self):
        """ワーカースレッドから積まれた UI コールバックをメインスレッドで実行する"""
        try:
            while True:
                try:
                    delay_ms, callback, args = self._ui_callback_queue.get_nowait()
                except queue.Empty:
                    break
                if delay_ms and delay_ms > 0:
                    with contextlib.suppress(tk.TclError):
                        self.root.after(delay_ms, callback, *args)
                else:
                    try:
                        callback(*args)
                    except Exception as exc:
                        with contextlib.suppress(Exception):
                            self._close_active_wait()
                        with contextlib.suppress(Exception):
                            self.status_msg_var.set(
                                f"内部処理でエラーが発生しました: {type(exc).__name__}: {exc}"
                            )
        finally:
            if self._is_ui_alive():
                with contextlib.suppress(tk.TclError):
                    self.root.after(50, self._poll_ui_callback_queue)

    # root.after はメインスレッド専用。ワーカーから呼ぶと Tcl の
    # スレッド安全性を破るため、呼び出し元スレッドを見てキュー経由に切り替える。
    # 戻り値（after ID）が要るのはメインスレッド側の用途だけという前提。
    def _safe_ui_after(self, delay_ms: int, callback, *args):
        # Tkinter はスレッド非安全なため、ワーカーからはキュー経由でメインへ渡す
        if threading.get_ident() != getattr(self, "_ui_thread_id", None):
            self._ui_callback_queue.put((delay_ms, callback, args))
            return None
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
        return "JSON" if self._normalize_storage_format(fmt) == "json" else "DB(SQLite)"

    def _get_active_storage_format(self) -> str:
        return self._normalize_storage_format(self.storage_format)

    # 保存先解決は「カスタム指定 > 制限フォルダ判定 > ユーザーフォルダ」の順。
    # Program Files 等の書き込み制限下ではプログラム隣に書けないため、
    # ロケーター（storage_location.db）の指す先と実ファイルの場所が
    # 食い違わないよう、解決結果は一箇所で決めて使い回すこと。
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

    def _ensure_locator_consent(self, prompt_if_missing: bool = True) -> bool:
        # 管理ファイル作成への同意は、設定ファイル保存への同意とは別に扱う
        if getattr(self, "_locator_consent", False) or self.storage_consent_granted:
            return True
        if not prompt_if_missing:
            return False

        locator_dir = os.path.normpath(os.path.dirname(self.storage_locator_path))
        agreed = ModernDialog.ask_yes_no(
            self.root,
            "管理ファイル（storage_location.db）の作成確認",
            "設定ファイルの保存先や形式、起動時の選択設定を記憶するため、\n"
            "管理ファイル（storage_location.db）を作成しますか？\n\n"
            f"・作成場所: {self.storage_locator_path}\n"
            f"・保存先フォルダ: {locator_dir}\n\n"
            "※「作成しない」を選んでもアプリは利用できますが、\n"
            "  保存先の記憶や起動時選択の保持は行われません。",
            confirm_text="作成する",
            cancel_text="作成しない",
        )
        self._locator_consent = bool(agreed)
        return self._locator_consent

    def _resolve_preferred_locator_path(self) -> str:
        prog_locator = os.path.normpath(
            os.path.join(self.app_base_dir, _DEFAULT_SETTING_DIRNAME, _LOCATOR_FILENAME)
        )
        legacy_locator = os.path.normpath(os.path.join(self.app_base_dir, _LOCATOR_FILENAME))
        user_locator = os.path.normpath(os.path.join(get_user_settings_dir(), _LOCATOR_FILENAME))

        # 旧配置（プログラム直下）から setting フォルダへ移行する
        if (
            os.path.isfile(legacy_locator)
            and not os.path.isfile(prog_locator)
            and not is_temp_path(legacy_locator)
        ):
            try:
                os.makedirs(os.path.dirname(prog_locator), exist_ok=True)
                shutil.copy2(legacy_locator, prog_locator)
                with contextlib.closing(sqlite3.connect(prog_locator)) as _conn:
                    _ok = _conn.execute("PRAGMA integrity_check").fetchone()
                if _ok and _ok[0] == "ok":
                    with contextlib.suppress(OSError):
                        os.remove(legacy_locator)
                else:
                    with contextlib.suppress(OSError):
                        os.remove(prog_locator)
                    return legacy_locator
            except (OSError, sqlite3.Error):
                if is_restricted_write_location(self.app_base_dir):
                    return user_locator
                return legacy_locator

        if os.path.isfile(prog_locator) and not is_temp_path(prog_locator):
            return prog_locator

        if not is_restricted_write_location(self.app_base_dir) and is_dir_writable(
            self.app_base_dir, create_if_missing=False
        ):
            return prog_locator

        return user_locator

    def _write_storage_locator(self):
        if not self._ensure_locator_consent(prompt_if_missing=False):
            return
        if is_temp_path(self.storage_locator_path) or is_temp_path(self.storage_path):
            return
        try:
            parent = os.path.dirname(self.storage_locator_path)
            if parent:
                os.makedirs(parent, exist_ok=True)
            with contextlib.closing(sqlite3.connect(self.storage_locator_path)) as conn, conn:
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

    def _read_startup_prompt_prefs(self) -> dict[str, str]:
        prefs = {
            "skip_duplicate_config_prompt": "0",
            "preferred_config_scope": "",
            "skip_user_config_prompt": "0",
            "preferred_user_config_action": "",
            "storage_format": "",
            "storage_path": "",
            "custom_storage_path": "",
            "keep_old_db_after_json": "",
        }
        candidate_locators = [
            self.storage_locator_path,
            os.path.normpath(os.path.join(self.default_settings_dir, _LOCATOR_FILENAME)),
        ]
        for loc_path in dict.fromkeys(candidate_locators):
            if not os.path.isfile(loc_path):
                continue
            try:
                with contextlib.closing(sqlite3.connect(loc_path)) as conn, conn:
                    rows = dict(conn.execute("SELECT key, value FROM locator").fetchall())
                for k in prefs:
                    if k in rows and rows[k]:
                        prefs[k] = str(rows[k])
                return prefs
            except sqlite3.Error:
                continue
        return prefs

    def _write_startup_prompt_prefs(self, updates: dict[str, str]) -> bool:
        if not updates or is_temp_path(self.storage_locator_path):
            return False
        if not self._ensure_locator_consent(prompt_if_missing=True):
            return False
        try:
            parent = os.path.dirname(self.storage_locator_path)
            if parent:
                os.makedirs(parent, exist_ok=True)
            with contextlib.closing(sqlite3.connect(self.storage_locator_path)) as conn, conn:
                conn.execute(
                    "CREATE TABLE IF NOT EXISTS locator (key TEXT PRIMARY KEY, value TEXT NOT NULL)"
                )
                conn.executemany(
                    "INSERT OR REPLACE INTO locator (key, value) VALUES (?, ?)",
                    [(k, str(v)) for k, v in updates.items()],
                )
                conn.commit()
            return True
        except (OSError, sqlite3.Error) as exc:
            self._set_status_safe("起動時の選択設定を保存できませんでした")
            if self._is_ui_alive():
                ModernDialog.show_warning(
                    self.root,
                    "起動時選択設定の保存エラー",
                    f"「次回から表示しない」などの起動時選択設定を保存できませんでした。\n"
                    f"保存先:\n{self.storage_locator_path}\n\n"
                    f"詳細: {exc}",
                )
            return False

    def _reset_startup_prompt_prefs(self) -> bool:
        return self._write_startup_prompt_prefs(
            {
                "skip_duplicate_config_prompt": "0",
                "preferred_config_scope": "",
                "skip_user_config_prompt": "0",
                "preferred_user_config_action": "",
            }
        )

    def _collect_existing_storage_candidates(self) -> list[dict]:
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

        # 管理ファイルに記録された保存先（カスタム保存先）を最優先で候補にする
        _prefs = self._read_startup_prompt_prefs()
        _loc_path = _prefs.get("storage_path", "")
        if _loc_path and os.path.isfile(_loc_path) and not is_temp_path(_loc_path):
            _fmt = self._normalize_storage_format(_prefs.get("storage_format", ""))
            try:
                _mtime = datetime.datetime.fromtimestamp(
                    os.path.getmtime(_loc_path)
                ).strftime("%Y-%m-%d %H:%M:%S")
            except (OSError, OverflowError, ValueError):
                _mtime = "不明"
            candidates.append({
                "scope": "保存先（管理ファイル記録）",
                "dir": os.path.dirname(_loc_path),
                "fmt": _fmt,
                "path": os.path.normpath(_loc_path),
                "mtime": _mtime,
                "custom": _prefs.get("custom_storage_path", ""),
            })
            seen_paths.add(os.path.normcase(os.path.abspath(_loc_path)))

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
                except (OSError, OverflowError, ValueError):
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
                user32.GetParent.argtypes = [wintypes.HWND]
                user32.GetParent.restype = wintypes.HWND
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
        dlg = tk.Toplevel(self.root)
        dlg.title("設定ファイルの読み込み元を選択")
        dlg.geometry("720x375")
        dlg.minsize(560, 290)
        dlg.resizable(True, True)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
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
        list_wrap.pack(fill=tk.BOTH, expand=True, pady=(0, 10))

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

        dont_ask_again_var = tk.BooleanVar(value=False)
        ModernCheckbutton(
            frame,
            text="次回からこの選択を記憶して確認を表示しない",
            variable=dont_ask_again_var,
            bg_outer=self.BG_CARD,
            font=("Meiryo UI", 9),
        ).pack(fill=tk.X, pady=(0, 10))

        chosen_idx = {"idx": 0}

        def confirm_choice():
            sel = lb.curselection()
            idx = int(sel[0]) if sel else 0
            chosen_idx["idx"] = idx
            picked_cand = candidates[idx]
            if dont_ask_again_var.get():
                self._write_startup_prompt_prefs(
                    {
                        "skip_duplicate_config_prompt": "1",
                        "preferred_config_scope": picked_cand["scope"],
                    }
                )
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

        def memory_only():
            chosen_idx["idx"] = -1
            dlg.destroy()

        RoundedButton(
            btn_row, text="メモリのみで続行", command=memory_only,
            bg_outer=self.BG_CARD, variant="subtle", width=156, height=30,
            radius=8, font=("Meiryo UI", 9),
        ).pack(side=tk.RIGHT, padx=(0, 8))

        dlg.bind("<Return>", lambda _e: confirm_choice())
        lb.bind("<Double-Button-1>", lambda _e: confirm_choice())

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        self._remove_sysmenu_style(dlg)
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()
        self.root.wait_window(dlg)
        if chosen_idx["idx"] < 0:
            return None
        return candidates[chosen_idx["idx"]]

    def _prompt_user_config_or_program_setting(self, user_candidates: list[dict]) -> dict | None:
        prog_dir = os.path.normpath(os.path.join(self.app_base_dir, _DEFAULT_SETTING_DIRNAME))
        prog_file = self._default_file_for_format(self.DEFAULT_STORAGE_FORMAT, prog_dir)
        prog_writable = not is_protected_install_dir(self.app_base_dir) and is_dir_writable(
            self.app_base_dir, create_if_missing=False
        )

        primary_user = user_candidates[0]
        user_list_text = "\n".join(
            f"  ・[{c['fmt'].upper()}] {c['path']} \n(更新: {c['mtime']})"
            for c in user_candidates[:4]
        )

        if not prog_writable:
            use_user = ModernDialog.ask_yes_no(
                self.root,
                "設定ファイルの選択（既存の設定ファイルが存在します）",
                "ユーザーフォルダに既存の設定ファイルがあります。\n"
                f"{user_list_text}\n\n"
                "※ プログラム直下は書き込みが制限される場所のため、\n"
                "   ユーザーフォルダの設定ファイルを読み込みますか？\n"
                "   （「メモリのみで続行」を選ぶとファイルは作成されず、\n"
                "    変更内容はアプリ終了時に破棄されます）",
                confirm_text="既存の設定を読み込む",
                cancel_text="メモリのみで続行",
                variant="primary",
            )
            return primary_user if use_user else None

        choice_dlg = ModernDialog(
            self.root,
            "設定ファイルの選択（既存の設定ファイルが存在します）",
            "ユーザーフォルダに既存の設定ファイルがあります。\n"
            f"{user_list_text}\n\n"
            "どちらを使用しますか？\n\n"
            "・既存の設定を読み込む\n"
            "  登録済みの設定・履歴・プリセットをそのまま引き継ぎます。\n\n"
            "・新規作成する（プログラム直下）\n"
            f"  「 {prog_dir} 」\n"
            "  に新規フォルダを作成し、新しい設定ファイルを用意します。\n"
            f"  作成場所: {prog_file}\n\n"
            "※ 右上の「×」で閉じた場合はファイルを作成せず、\n"
            "  変更内容はアプリ終了時に破棄されます。",
            kind="question",
            confirm_text="既存の設定を読み込む",
            cancel_text="新規作成する",
            confirm_variant="primary",
            wraplength=640,
        )
        self.root.wait_window(choice_dlg)
        if choice_dlg.closed_by_x:
            return None

        remember_choice = ModernDialog.ask_yes_no(
            self.root,
            "次回以降の表示設定",
            "次回起動時も同じ選択を自動で適用し、この確認画面を\n"
            "表示しないようにしますか？",
            confirm_text="次回から表示しない",
            cancel_text="毎回確認する",
            variant="primary",
        )
        if remember_choice:
            self._write_startup_prompt_prefs(
                {
                    "skip_user_config_prompt": "1",
                    "preferred_user_config_action": (
                        "use_user" if choice_dlg.result else "create_program"
                    ),
                }
            )

        if choice_dlg.result:
            return primary_user

        if not is_dir_writable(prog_dir, create_if_missing=True):
            ModernDialog.show_warning(
                self.root,
                "フォルダ作成エラー",
                f"プログラム直下に設定フォルダを作成できませんでした:\n{prog_dir}\n\n"
                "ユーザーフォルダの設定ファイルを読み込みます。",
            )
            return primary_user

        return {
            "scope": "プログラム直下",
            "dir": prog_dir,
            "fmt": self.DEFAULT_STORAGE_FORMAT,
            "path": prog_file,
            "is_new_program_setting": True,
        }

    def _prompt_delete_stale_db_when_json_exists(self, json_path: str):
        if not json_path or is_temp_path(json_path):
            return

        abs_json = os.path.normcase(os.path.realpath(os.path.abspath(json_path)))
        parent_dir = os.path.dirname(os.path.realpath(os.path.abspath(json_path)))
        db_path = os.path.normpath(os.path.join(parent_dir, f"{_CONFIG_BASENAME}.db"))
        abs_db = os.path.normcase(os.path.realpath(os.path.abspath(db_path)))

        if abs_json == abs_db or not os.path.isfile(db_path):
            return

        if self._read_startup_prompt_prefs().get("keep_old_db_after_json") == db_path:
            return
        should_delete, closed_x = ModernDialog.ask_yes_no_ex(
            self.root,
            "旧DBファイルの削除確認",
            f"JSON設定ファイルが見つかりました:\n{json_path}\n\n"
            f"同じ場所に古いDBファイルが存在します:\n{db_path}\n\n"
            "この .db ファイル（および関連する -wal / -shm）を削除しますか？",
            confirm_text="削除する",
            cancel_text="残す",
            variant="primary",
            kind="warning",
        )
        if not should_delete:
            if not closed_x:
                self._write_startup_prompt_prefs({"keep_old_db_after_json": db_path})
            self._set_status_safe(f"旧DBファイルを残しました: {db_path}")
            return

        failed_msgs: list[str] = []
        ok_main, main_err = self._safe_remove_file_with_retry(db_path)
        if not ok_main and main_err:
            failed_msgs.append(main_err)

        failed_msgs.extend(self._remove_sidecar_files(db_path))

        if failed_msgs:
            ModernDialog.show_warning(
                self.root,
                "旧DB削除スキップ（使用中の可能性）",
                "ファイルが使用中などの理由で、一部の旧DBファイルを削除できませんでした。\n"
                "JSON設定ファイルの利用は継続できます。アプリ終了後に該当ファイルを確認・削除してください。\n\n"
                + "\n".join(failed_msgs),
            )
            self._set_status_safe("旧DBファイルが使用中のため削除をスキップしました")
        else:
            self._set_status_safe(f"旧DBファイルを削除しました: {db_path}")

    def _detect_existing_storage(self):
        candidates = self._collect_existing_storage_candidates()
        prog_candidates = [c for c in candidates if c["scope"] == "プログラム直下"]
        user_candidates = [c for c in candidates if c["scope"] == "ユーザーフォルダ"]
        prompt_prefs = self._read_startup_prompt_prefs()

        locator_candidates = [
            c for c in candidates if c["scope"] == "保存先（管理ファイル記録）"
        ]
        if locator_candidates:
            picked = locator_candidates[0]
            self.default_settings_dir = picked["dir"]
            if picked["fmt"] == "json":
                self._prompt_delete_stale_db_when_json_exists(picked["path"])
            return picked["fmt"], picked["path"], picked.get("custom", "")

        if prog_candidates and user_candidates:
            picked = None
            if prompt_prefs.get("skip_duplicate_config_prompt") == "1":
                pref_scope = prompt_prefs.get("preferred_config_scope", "")
                matched = [c for c in candidates if c["scope"] == pref_scope]
                if matched:
                    picked = matched[0]

            if picked is None:
                picked = self._prompt_choose_storage_candidate(candidates)
            if picked is None:
                return None, None, "__CANCELLED_EXISTING_USER__"

            self.default_settings_dir = picked["dir"]
            if picked["fmt"] == "json":
                self._prompt_delete_stale_db_when_json_exists(picked["path"])
            return picked["fmt"], picked["path"], ""

        if prog_candidates:
            picked = prog_candidates[0]
            self.default_settings_dir = picked["dir"]
            if picked["fmt"] == "json":
                self._prompt_delete_stale_db_when_json_exists(picked["path"])
            return picked["fmt"], picked["path"], ""

        if user_candidates:
            if prompt_prefs.get("skip_user_config_prompt") == "1":
                action = prompt_prefs.get("preferred_user_config_action", "")
                if action == "use_user":
                    picked = user_candidates[0]
                    self.default_settings_dir = picked["dir"]
                    if picked["fmt"] == "json":
                        self._prompt_delete_stale_db_when_json_exists(picked["path"])
                    return picked["fmt"], picked["path"], ""
                if action == "create_program":
                    prog_dir = os.path.normpath(
                        os.path.join(self.app_base_dir, _DEFAULT_SETTING_DIRNAME)
                    )
                    if is_dir_writable(prog_dir, create_if_missing=True):
                        self.default_settings_dir = prog_dir
                        self.uses_user_settings_dir = False
                        return None, None, "__NEW_PROGRAM_SETTING__"

            picked = self._prompt_user_config_or_program_setting(user_candidates)
            if picked is None:
                return None, None, "__CANCELLED_EXISTING_USER__"
            self.default_settings_dir = picked["dir"]
            if picked.get("is_new_program_setting"):
                self.uses_user_settings_dir = False
                return None, None, "__NEW_PROGRAM_SETTING__"
            if picked["fmt"] == "json":
                self._prompt_delete_stale_db_when_json_exists(picked["path"])
            return picked["fmt"], picked["path"], ""
        return None, None, ""

    def _set_status_safe(self, message: str):
        if hasattr(self, "status_msg_var") and self._is_ui_alive():
            with contextlib.suppress(tk.TclError):
                self.status_msg_var.set(message)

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
                self.store.set_target(self.storage_format, user_file, consent=True)
                try:
                    self._create_storage_backend_direct(self.storage_format, self.storage_path)
                    if snapshot:
                        self._import_store_snapshot(snapshot)
                    self._write_storage_locator()
                    self._set_status_safe(f"保存先をユーザー領域へ切り替えました: {user_file}")
                    return True
                except (OSError, sqlite3.Error) as exc2:
                    ModernDialog.show_warning(
                        self.root,
                        "保存先切替エラー",
                        f"ユーザー領域への保存にも失敗しました。\nメモリ上のみで動作を継続します。\n\n{exc2}",
                    )

        self.store.consent_granted = False
        self.store.load_snapshot_to_memory(snapshot)
        self._set_status_safe("設定ファイルの保存に失敗したため、メモリ上のみで動作を継続しています")
        return False

    def _init_storage_with_consent(self):
        found_fmt, found_path, found_custom = self._detect_existing_storage()
        if found_fmt and found_path:
            self.custom_storage_path = found_custom
            self.store.set_target(found_fmt, found_path, consent=True)
            self.is_first_run = False
            if self._ensure_storage_initialized():
                self._write_storage_locator()
            return

        if found_custom == "__CANCELLED_EXISTING_USER__":
            self.is_first_run = False
            self._startup_memory_only = True
            self.custom_storage_path = self.DEFAULT_CUSTOM_STORAGE_PATH
            self.store.set_target(
                self.DEFAULT_STORAGE_FORMAT,
                self._default_file_for_format(self.DEFAULT_STORAGE_FORMAT, self.default_settings_dir),
                consent=False,
            )
            return

        create_prog_setting_now = found_custom == "__NEW_PROGRAM_SETTING__"
        self.is_first_run = True
        self.custom_storage_path = self.DEFAULT_CUSTOM_STORAGE_PATH
        self.store.set_target(
            self.DEFAULT_STORAGE_FORMAT,
            self._default_file_for_format(self.DEFAULT_STORAGE_FORMAT, self.default_settings_dir),
            consent=False,
        )

        if create_prog_setting_now:
            self.store.consent_granted = True
            if self._ensure_storage_initialized():
                self._set_settings_bulk({"auto_save_texts": "1", "auto_save_layout": "1"})
                self._write_storage_locator()
            return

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
        if agreed:
            self.store.consent_granted = True
            if self._ensure_storage_initialized():
                self._set_settings_bulk({"auto_save_texts": "1", "auto_save_layout": "1"})
                self._write_storage_locator()

    def _create_storage_backend_direct(self, fmt: str, filepath: str):
        fmt_clean = self._normalize_storage_format(fmt)
        parent = os.path.dirname(filepath)
        if parent:
            os.makedirs(parent, exist_ok=True)
        if fmt_clean == "json":
            if not os.path.isfile(filepath):
                self.store.write_json_atomic(
                    {"settings": {}, "history": {}, "presets": {}}, filepath=filepath
                )
        else:
            with contextlib.closing(sqlite3.connect(filepath)) as conn, conn:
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
                for col_name in (
                    "preserve_dates",
                    "preserve_mtime",
                    "preserve_ctime",
                    "preserve_atime",
                    "regex_options",
                ):
                    if col_name not in existing_cols:
                        default_val = "" if col_name == "regex_options" else "0"
                        conn.execute(
                            f"ALTER TABLE presets ADD COLUMN {col_name} TEXT NOT NULL DEFAULT '{default_val}'"
                        )
                conn.commit()

    def _ensure_storage_initialized(self, allow_fallback: bool = True) -> bool:
        if not self.storage_consent_granted:
            return False
        fmt_clean = self._normalize_storage_format(self.storage_format)
        target_path = self.storage_path
        if is_temp_path(target_path):
            target_path = self._default_file_for_format(fmt_clean, self.default_settings_dir)
            self.store.set_target(fmt_clean, target_path)
        try:
            self._create_storage_backend_direct(fmt_clean, target_path)
            return True
        except (OSError, sqlite3.Error) as exc:
            if not allow_fallback:
                raise
            return self._fallback_storage_to_user_or_memory(target_path, str(exc))

    def _quarantine_corrupt_json_file(self, filepath: str) -> str | None:
        if not os.path.isfile(filepath):
            return None
        stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
        quarantine_path = f"{filepath}.corrupt_{stamp}"
        try:
            # 既存ファイル／リンク先を上書きしない排他的コピー
            return _copy_file_exclusive(filepath, quarantine_path)
        except OSError:
            return None

    def _read_json_store(self) -> dict:
        if not os.path.isfile(self.storage_path):
            return {"settings": {}, "history": {}, "presets": {}}
        data, is_corrupt = self.store.read_json_cached(self.storage_path)
        if not is_corrupt:
            return data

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
        try:
            self.store.write_json_atomic(payload, filepath=self.storage_path)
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
            settings_out = dict(self.store._mem_settings)
            for cat, rows in self.store._mem_history.items():
                history_out[cat] = [{"item": it, "updated_at": ts} for it, ts in rows]
            for name, p_d in self.store._mem_presets.items():
                presets_out[name] = dict(p_d)
            return {"settings": settings_out, "history": history_out, "presets": presets_out}

        if self.storage_format == "json":
            return self._read_json_store()

        try:
            with contextlib.closing(sqlite3.connect(self.storage_path)) as conn, conn:
                for k, v in conn.execute("SELECT key, value FROM settings"):
                    if isinstance(k, str) and v is not None:
                        settings_out[k] = v if isinstance(v, str) else str(v)
                for cat, it, ts in conn.execute("SELECT category, item, updated_at FROM history"):
                    if isinstance(cat, str) and isinstance(it, str):
                        history_out.setdefault(cat, []).append(
                            {"item": it, "updated_at": _safe_float(ts, 0.0)}
                        )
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
            with contextlib.closing(sqlite3.connect(filepath)) as conn, conn:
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
            self.store.load_snapshot_to_memory(snapshot)
            return

        if self.storage_format == "json":
            if self._json_store_corrupted:
                return
            self._write_json_store(snapshot)
            return

        if not self._ensure_storage_initialized():
            return
        try:
            with contextlib.closing(sqlite3.connect(self.storage_path)) as conn, conn:
                settings_snap = snapshot.get("settings")
                if isinstance(settings_snap, dict):
                    for k, v in settings_snap.items():
                        conn.execute(
                            "INSERT OR REPLACE INTO settings (key, value) VALUES (?, ?)",
                            (str(k), str(v)),
                        )
                history_snap = snapshot.get("history")
                if isinstance(history_snap, dict):
                    for cat, entries in history_snap.items():
                        if not isinstance(entries, list):
                            continue
                        for ent in entries:
                            if not isinstance(ent, dict):
                                continue
                            conn.execute(
                                "INSERT OR REPLACE INTO history (category, item, updated_at) VALUES (?, ?, ?)",
                                (
                                    str(cat),
                                    str(ent.get("item", "")),
                                    _safe_float(ent.get("updated_at"), 0.0),
                                ),
                            )
                presets_snap = snapshot.get("presets")
                for name, p_ent in (
                    presets_snap.items() if isinstance(presets_snap, dict) else []
                ):
                    if not isinstance(p_ent, dict):
                        continue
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
                            _safe_float(p_ent.get("updated_at"), 0.0),
                        ),
                    )
                conn.commit()
        except (OSError, sqlite3.Error) as exc:
            self._fallback_storage_to_user_or_memory(self.storage_path, str(exc), snapshot=snapshot)

    def _safe_remove_file_with_retry(self, target_path: str) -> tuple[bool, str | None]:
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
        failed: list[str] = []
        for suffix in ("-wal", "-shm"):
            sidecar = f"{base_file_path}{suffix}"
            if os.path.isfile(sidecar):
                ok, err_msg = self._safe_remove_file_with_retry(sidecar)
                if not ok and err_msg:
                    failed.append(err_msg)
        return failed

    def _prompt_old_db_action_after_json_migration(self, old_db_path: str) -> str:
        dlg = tk.Toplevel(self.root)
        dlg.title("旧DBファイルの取り扱い選択")
        dlg.geometry("540x240")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        apply_titlebar_color(dlg, self.BG_CARD)

        prev_grab = None
        with contextlib.suppress(tk.TclError):
            prev_grab = self.root.grab_current()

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

        def _on_dlg_destroy(ev=None):
            if ev is not None and ev.widget is not dlg:
                return
            if prev_grab is not None:
                with contextlib.suppress(tk.TclError):
                    if prev_grab.winfo_exists():
                        prev_grab.grab_set()
                        prev_grab.lift()
                        prev_grab.focus_set()

        dlg.bind("<Escape>", lambda _e: _select_and_close("keep"))
        dlg.protocol("WM_DELETE_WINDOW", lambda: _select_and_close("keep"))
        dlg.bind("<Destroy>", _on_dlg_destroy, add="+")

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()
        self.root.wait_window(dlg)
        return chosen_action["val"]

    def _dispose_migrated_old_storage(self, old_storage_path: str, old_fmt: str):
        if not old_storage_path or not os.path.isfile(old_storage_path):
            return
        if os.path.normcase(os.path.abspath(old_storage_path)) == os.path.normcase(
            os.path.abspath(self.storage_path)
        ):
            return

        if old_fmt == "db" and self.storage_format == "json":
            action = self._prompt_old_db_action_after_json_migration(old_storage_path)
            if action == "keep":
                self._set_status_safe(f"旧DBファイルを残しました: {old_storage_path}")
                return

            failed: list[str] = []
            if action == "backup":
                stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
                bak_old = f"{old_storage_path}.{stamp}.migrated_bak"
                try:
                    bak_old = _copy_file_exclusive(old_storage_path, bak_old)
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
                self._set_status_safe("旧DBファイルが使用中のため削除をスキップしました（JSON移行は完了）")
            else:
                verb = "退避して削除" if action == "backup" else "削除"
                self._set_status_safe(f"旧DBファイルを{verb}しました: {old_storage_path}")
            return

        bak_old = f"{old_storage_path}.migrated_bak"
        try:
            bak_old = _copy_file_exclusive(old_storage_path, bak_old)
        except OSError as exc:
            # 退避できていない原本は削除しない
            self._set_status_safe(f"旧設定ファイルの退避に失敗したため削除を中止しました: {exc}")
            return
        norm_bak = os.path.normpath(bak_old)
        if norm_bak not in self._migrated_bak_paths:
            self._migrated_bak_paths.append(norm_bak)
        self._safe_remove_file_with_retry(old_storage_path)
        self._remove_sidecar_files(old_storage_path)

    def _rollback_storage_change(
        self,
        prev_fmt: str,
        prev_path: str,
        prev_custom_path: str,
        prev_corrupted: bool,
        failed_target_path: str,
        snapshot: dict | None = None,
        target_backup_path: str | None = None,
    ):
        self.custom_storage_path = prev_custom_path
        self.store.set_target(prev_fmt, prev_path, consent=self.storage_consent_granted)
        self._json_store_corrupted = prev_corrupted

        if prev_fmt == "json" and not prev_corrupted and snapshot is not None:
            with contextlib.suppress(Exception):
                self.store.write_json_atomic(snapshot, filepath=prev_path)

        with contextlib.suppress(Exception):
            self._ensure_storage_initialized(allow_fallback=False)
            self._write_storage_locator()
            self._set_settings_bulk(
                {
                    "storage_format": self.storage_format,
                    "custom_storage_path": self.custom_storage_path,
                }
            )

        if failed_target_path and os.path.isfile(failed_target_path):
            abs_failed = os.path.normcase(os.path.realpath(os.path.abspath(failed_target_path)))
            abs_prev = os.path.normcase(os.path.realpath(os.path.abspath(prev_path)))
            if abs_failed != abs_prev and not is_temp_path(failed_target_path):
                if target_backup_path and os.path.isfile(target_backup_path):
                    # 移行前から存在したファイルは退避コピーから復元する
                    with contextlib.suppress(OSError):
                        os.replace(target_backup_path, failed_target_path)
                elif target_backup_path is None:
                    # 今回の移行で新規作成されたファイルだけを削除する
                    self._safe_remove_file_with_retry(failed_target_path)
                    self._remove_sidecar_files(failed_target_path)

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
            self.custom_storage_path = raw_path
            self.store.set_target(fmt_clean, target_path, consent=True)
            if not self._ensure_storage_initialized():
                return False
            self._import_store_snapshot(snap)
            self._set_settings_bulk({"auto_save_texts": "1", "auto_save_layout": "1"})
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
        old_custom_path = self.custom_storage_path
        old_json_corrupted = self._json_store_corrupted
        snap = self._export_current_store_snapshot()

        # 移行先に既存ファイルがある場合は上書き前に退避し、
        # ロールバック時に復元できるようにする
        target_backup_path: str | None = None
        if os.path.isfile(target_path):
            try:
                stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
                target_backup_path = _copy_file_exclusive(
                    target_path, f"{target_path}.{stamp}.pre_migration_bak"
                )
            except OSError as exc:
                ModernDialog.show_warning(
                    self.root,
                    "移行先の退避エラー",
                    f"移行先の既存ファイルを退避できないため、変更を中止しました。\n\n{exc}",
                )
                return False

        self.custom_storage_path = raw_path
        self.store.set_target(fmt_clean, target_path, consent=True)
        if fmt_clean == "json":
            self._json_store_corrupted = False
        if not self._ensure_storage_initialized():
            self._rollback_storage_change(
                prev_fmt=old_fmt,
                prev_path=old_storage_path,
                prev_custom_path=old_custom_path,
                prev_corrupted=old_json_corrupted,
                failed_target_path=target_path,
                snapshot=snap,
                target_backup_path=target_backup_path,
            )
            return False

        self._import_store_snapshot(snap)
        self._set_settings_bulk(
            {
                "storage_format": self.storage_format,
                "custom_storage_path": self.custom_storage_path,
            }
        )

        if not self._verify_store_integrity(self.storage_format, self.storage_path, snap):
            self._rollback_storage_change(
                prev_fmt=old_fmt,
                prev_path=old_storage_path,
                prev_custom_path=old_custom_path,
                prev_corrupted=old_json_corrupted,
                failed_target_path=target_path,
                snapshot=snap,
                target_backup_path=target_backup_path,
            )
            self._set_status_safe("移行先ファイルの整合性確認に失敗したため、元の保存先へ戻しました")
            if self._is_ui_alive():
                ModernDialog.show_warning(
                    self.root,
                    "保存先変更のロールバック",
                    "移行先ファイルの整合性確認に失敗したため、保存先の変更を取り消し\n"
                    "元の設定ファイルへロールバックしました。\n\n"
                    f"・復元した保存先: {old_storage_path}\n"
                    f"・検証失敗パス: {target_path}",
                )
            return False

        if target_backup_path:
            self._safe_remove_file_with_retry(target_backup_path)
        self._write_storage_locator()
        self._dispose_migrated_old_storage(old_storage_path, old_fmt)
        return True

    def _load_settings(self):
        if self.storage_consent_granted:
            saved_fmt = self._get_setting("storage_format", self.storage_format)
            fmt_clean = self._normalize_storage_format(saved_fmt)
            saved_custom = self._sanitize_storage_path(
                self._get_setting("custom_storage_path", self.custom_storage_path)
            )
            self.custom_storage_path = saved_custom
            resolved = self._resolve_storage_file_path(fmt_clean, self.custom_storage_path)
            target_p = (
                resolved
                if not is_temp_path(resolved)
                else self._default_file_for_format(fmt_clean, self.default_settings_dir)
            )
            self.store.set_target(fmt_clean, target_p)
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
        self.backup_dir_prompt_dismissed = (
            self._get_setting("backup_dir_prompt_dismissed", "0") == "1"
        )
        bk_gens_str = self._get_setting("backup_max_gens", self.DEFAULT_BACKUP_MAX_GENS)
        self.backup_max_gens = _parse_bounded_int(
            bk_gens_str, int(self.DEFAULT_BACKUP_MAX_GENS), 0, 100
        )

        self.beginner_mode = (
            self._get_setting("beginner_mode_enabled", self.DEFAULT_BEGINNER_MODE) == "1"
        )
        self.beginner_simple_mode = (
            self._get_setting("beginner_simple_mode_enabled", "0") == "1"
        )
        _hidden_raw = self._get_setting(
            "beginner_hidden_items", "filter,exclude,encoding,newline,dates"
        )
        self.beginner_hidden_items = {
            x.strip() for x in _hidden_raw.split(",") if x.strip()
        }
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
        _entity_default_mode = (
            ENTITY_MODE_NAMED
            if resolve_named_entities_json_path(self.app_base_dir)
            else ENTITY_MODE_NUMERIC
        )
        self.entity_convert_mode = entity_mode_to_key(
            self._get_setting("entity_convert_mode", _entity_default_mode)
        )
        self.entity_prompt_dismissed = (
            self._get_setting("entity_prompt_dismissed", "0") == "1"
        )
        self.entity_prompt_choice = (
            self._get_setting("entity_prompt_choice", "1") == "1"
        )
        fs_str = self._get_setting("editor_font_size", str(self.DEFAULT_EDITOR_FONT_SIZE))
        self.editor_font_size = _parse_bounded_int(
            fs_str, self.DEFAULT_EDITOR_FONT_SIZE, 8, 24
        )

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
        self.history_limit = _parse_bounded_int(
            h_lim_str, int(self.DEFAULT_HISTORY_LIMIT), 1, 1000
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
            w_val = _parse_bounded_int(w_str, 0, 0, 2000)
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
            if self.is_first_run or getattr(self, "_startup_memory_only", False)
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
            sash_val = _parse_bounded_int(v_sash, 0, 0, 100000)
            if sash_val > 0 and paned_h > 160:
                y_pos = max(80, min(sash_val, paned_h - 80))
                try:
                    self.right_paned.sash_place(0, 0, y_pos)
                except tk.TclError:
                    pass

        self._apply_auto_sizer("equal", force=True)
        self._safe_ui_after(0, self._apply_app_icon)

    def _get_setting(self, key: str, default: str = "") -> str:
        if not self.storage_consent_granted:
            return self.store._mem_settings.get(key, default)
        if self.storage_format == "json":
            store = self._read_json_store()
            return str(store["settings"].get(key, default))
        try:
            with contextlib.closing(sqlite3.connect(self.storage_path)) as conn, conn:
                cur = conn.execute("SELECT value FROM settings WHERE key = ?", (key,))
                row = cur.fetchone()
                if not row or row[0] is None:
                    return default
                return row[0] if isinstance(row[0], str) else str(row[0])
        except sqlite3.Error:
            return default

    def _set_setting(self, key: str, value: str):
        self._set_settings_bulk({key: value})

    def _set_settings_bulk(self, items: dict[str, str]):
        if not items:
            return
        for k, v in items.items():
            self.store._mem_settings[k] = str(v)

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
            with contextlib.closing(sqlite3.connect(self.storage_path)) as conn, conn:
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
        if not val and category != "after_text_hist":
            return
        if category == "dir" and is_temp_path(val):
            return
        now_ts = datetime.datetime.now().timestamp()

        rows = [(it, ts) for it, ts in self.store._mem_history.get(category, []) if it != val]
        rows.append((val, now_ts))
        rows.sort(key=lambda r: r[1], reverse=True)
        self.store._mem_history[category] = rows[:max_items]

        if not self.storage_consent_granted:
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
            with contextlib.closing(sqlite3.connect(self.storage_path)) as conn, conn:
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
        if not self.storage_consent_granted:
            rows = sorted(self.store._mem_history.get(category, []), key=lambda r: r[1], reverse=True)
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
            with contextlib.closing(sqlite3.connect(self.storage_path)) as conn, conn:
                cur = conn.execute(
                    "SELECT item FROM history WHERE category = ? ORDER BY updated_at DESC LIMIT ?",
                    (category, max_items),
                )
                items_out = [row[0] for row in cur.fetchall() if isinstance(row[0], str)]
                return [p for p in items_out if not is_temp_path(p)] if category == "dir" else items_out
        except sqlite3.Error:
            return []

    def _clear_all_history(self):
        if not ModernDialog.ask_yes_no(
            self.root,
            "履歴の削除確認",
            "保存されている入力履歴（フォルダ・フィルタ・除外・検索／置換テキスト）を\n"
            "すべて削除しますか？",
            confirm_text="すべて削除",
            cancel_text="キャンセル",
            kind="warning",
        ):
            return
        self.store._mem_history.clear()
        if self.storage_consent_granted:
            if self.storage_format == "json":
                if not self._json_store_corrupted:
                    store = self._read_json_store()
                    store["history"] = {}
                    self._write_json_store(store)
            else:
                with contextlib.suppress(OSError, sqlite3.Error):
                    with contextlib.closing(
                        sqlite3.connect(self.storage_path)
                    ) as conn, conn:
                        conn.execute("DELETE FROM history")
                        conn.commit()
        self._load_history_to_combos()
        self.status_msg_var.set("入力履歴をすべて削除しました")

    def _save_preset_to_db(
        self,
        name: str,
        before_str: str,
        after_str: str,
        preserve_dates: bool = False,
        preserve_mtime: bool = False,
        preserve_ctime: bool = False,
        preserve_atime: bool = False,
        regex_options: dict | None = None,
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

        self.store._mem_presets[name] = {
            "before_text": before_str,
            "after_text": after_str,
            "preserve_dates": pd_val,
            "preserve_mtime": pm_val,
            "preserve_ctime": pc_val,
            "preserve_atime": pa_val,
            "regex_options": (
                json.dumps(regex_options, ensure_ascii=False)
                if isinstance(regex_options, dict)
                else str(
                    self.store._mem_presets.get(name, {}).get("regex_options", "")
                )
            ),
            "updated_at": now_ts,
        }

        if not self.storage_consent_granted:
            return

        if self.storage_format == "json":
            if self._json_store_corrupted:
                return
            store = self._read_json_store()
            store["presets"][name] = dict(self.store._mem_presets[name])
            self._write_json_store(store)
            return

        if not self._ensure_storage_initialized():
            return
        try:
            with contextlib.closing(sqlite3.connect(self.storage_path)) as conn, conn:
                conn.execute(
                    """
                    INSERT OR REPLACE INTO presets
                    (name, before_text, after_text, preserve_dates, preserve_mtime, preserve_ctime, preserve_atime, regex_options, updated_at)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    (
                        name,
                        before_str,
                        after_str,
                        pd_val,
                        pm_val,
                        pc_val,
                        pa_val,
                        self.store._mem_presets[name]["regex_options"],
                        now_ts,
                    ),
                )
                conn.commit()
        except (OSError, sqlite3.Error) as exc:
            self._fallback_storage_to_user_or_memory(self.storage_path, str(exc))

    def _get_presets(self) -> list[dict]:
        if not self.storage_consent_granted:
            items = sorted(self.store._mem_presets.items(), key=lambda kv: kv[1]["updated_at"], reverse=True)
            return [
                {
                    "name": k,
                    "before_text": v.get("before_text", ""),
                    "after_text": v.get("after_text", ""),
                    "preserve_dates": v.get("preserve_dates", "0") == "1",
                    "preserve_mtime": v.get("preserve_mtime", "0") == "1",
                    "preserve_ctime": v.get("preserve_ctime", "0") == "1",
                    "preserve_atime": v.get("preserve_atime", "0") == "1",
                    "regex_options": _parse_preset_regex_options(
                        v.get("regex_options")
                    ),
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
                    "regex_options": _parse_preset_regex_options(
                        v.get("regex_options")
                    ),
                }
                for k, v in items
            ]

        self._ensure_storage_initialized()
        try:
            with contextlib.closing(sqlite3.connect(self.storage_path)) as conn, conn:
                cur = conn.execute(
                    "SELECT name, before_text, after_text, preserve_dates, preserve_mtime, preserve_ctime, preserve_atime, regex_options "
                    "FROM presets ORDER BY updated_at DESC"
                )
                return [
                    {
                        "name": str(r[0]),
                        "before_text": r[1] if isinstance(r[1], str) else "",
                        "after_text": r[2] if isinstance(r[2], str) else "",
                        "preserve_dates": str(r[3]) == "1",
                        "preserve_mtime": str(r[4]) == "1",
                        "preserve_ctime": str(r[5]) == "1",
                        "preserve_atime": str(r[6]) == "1",
                        "regex_options": _parse_preset_regex_options(
                            r[7] if len(r) > 7 else None
                        ),
                    }
                    for r in cur.fetchall()
                ]
        except sqlite3.Error:
            return []

    def _delete_preset_from_db(self, name: str):
        self.store._mem_presets.pop(name, None)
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
            with contextlib.closing(sqlite3.connect(self.storage_path)) as conn, conn:
                conn.execute("DELETE FROM presets WHERE name = ?", (name,))
                conn.commit()
        except sqlite3.Error:
            pass

    def _apply_saved_column_widths(self):
        for cid, w_val in self.saved_col_widths.items():
            with contextlib.suppress(tk.TclError):
                self.tree.column(cid, width=w_val)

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
        with contextlib.suppress(tk.TclError):
            self.tree.column("#0", width=check_w)
            self.saved_col_widths["#0"] = check_w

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
            with contextlib.suppress(tk.TclError):
                self.tree.column(cid, width=w_val)
                self.saved_col_widths[cid] = w_val

    def _capture_current_column_widths(self) -> dict[str, str]:
        result: dict[str, str] = {}
        all_col_keys = ["#0"] + [col[0] for col in self.ALL_COLUMNS]
        for cid in all_col_keys:
            with contextlib.suppress(tk.TclError):
                w = int(self.tree.column(cid, "width"))
                if 24 <= w <= 2000:
                    self.saved_col_widths[cid] = w
                    result[f"col_width_{cid}"] = str(w)
        return result

    def _schedule_save_texts(self):
        if self._is_loading_ui or not self.auto_save_texts_var.get():
            return
        if self._text_save_after_id is not None:
            with contextlib.suppress(tk.TclError):
                self.root.after_cancel(self._text_save_after_id)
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
        self._set_settings_bulk({"before_text": before_val, "after_text": after_val})

    def _schedule_save_layout(self):
        if self._is_loading_ui:
            return
        if self._layout_save_after_id is not None:
            with contextlib.suppress(tk.TclError):
                self.root.after_cancel(self._layout_save_after_id)
        self._layout_save_after_id = self._safe_ui_after(500, self._save_all_ui_state_now)

    def _save_all_ui_state_now(self):
        # 連続置換中は一時値（確認OFF・実行中ルール）を保存しない。
        # クラッシュ時に次回起動へ一時値が復元されるのを防ぐ。
        if getattr(self, "_sequential_rules_active", False):
            return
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
            "preserve_mtime_enabled": "1" if self.preserve_mtime_var.get() else "0",
            "preserve_ctime_enabled": "1" if self.preserve_ctime_var.get() else "0",
            "preserve_atime_enabled": "1" if self.preserve_atime_var.get() else "0",
            "preview_before_replace": "1" if self.preview_before_replace else "0",
            "confirm_search": "1" if self.confirm_search else "0",
            "confirm_replace": "1" if self.confirm_replace else "0",
            "sync_text_scroll": "1" if self.sync_text_scroll else "0",
            "zero_row_mode": self.zero_row_mode,
            "history_limit": str(self.history_limit),
            "backup_enabled": "1" if self.backup_enabled else "0",
            "backup_dir_path": safe_backup_dir,
            "backup_dir_prompt_dismissed": (
                "1" if self.backup_dir_prompt_dismissed else "0"
            ),
            "backup_max_gens": str(self.backup_max_gens),
            "beginner_mode_enabled": "1" if self.beginner_mode else "0",
            "beginner_simple_mode_enabled": "1" if self.beginner_simple_mode else "0",
            "beginner_hidden_items": ",".join(sorted(self.beginner_hidden_items)),
            "demo_completed_once": "1" if self.demo_completed_once else "0",
            "regex_enabled": "1" if self.regex_enabled else "0",
            "regex_mode": regex_mode_to_key(self.regex_mode),
            "regex_multiline": "1" if self.regex_multiline else "0",
            "regex_dotall": "1" if self.regex_dotall else "0",
            "regex_ignorecase": "1" if self.regex_ignorecase else "0",
            "syntax_highlight_enabled": "1" if self.syntax_highlight_enabled else "0",
            "syntax_language": self.syntax_language,
            "syntax_ext_file_path": safe_syn_ext,
            "exec_option_enabled": "1" if self.exec_option_enabled else "0",
            "exec_program_path": (
                "" if is_temp_path(self.exec_program_path) else self.exec_program_path
            ),
            "exec_extra_args": self.exec_extra_args,
            "special_glyph_enabled": "1" if self.special_glyph_enabled else "0",
            "entity_convert_enabled": "1" if self.entity_convert_enabled else "0",
            "entity_convert_mode": entity_mode_to_key(self.entity_convert_mode),
            "entity_prompt_dismissed": "1" if self.entity_prompt_dismissed else "0",
            "entity_prompt_choice": "1" if self.entity_prompt_choice else "0",
            "editor_font_size": str(self.editor_font_size),
        }

        if self.auto_save_texts_var.get():
            data["before_text"] = b_txt
            data["after_text"] = a_txt
        else:
            data["before_text"] = ""
            data["after_text"] = ""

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

            with contextlib.suppress(tk.TclError):
                _, v_y = self.right_paned.sash_coord(0)
                if v_y > 40:
                    data["right_paned_sash"] = str(v_y)

            with contextlib.suppress(tk.TclError):
                is_zoomed = self.root.state() == "zoomed"
                data["window_zoomed"] = "1" if is_zoomed else "0"
                if not is_zoomed:
                    data["window_geometry"] = self.root.geometry()
        else:
            for _k in ("last_dir", "last_filter", "last_exclude",
                       "window_geometry", "right_paned_sash"):
                data[_k] = ""
            data["window_zoomed"] = "0"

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
        apply_titlebar_color(dlg, self.BG_CARD)

        prev_grab = None
        with contextlib.suppress(tk.TclError):
            prev_grab = self.root.grab_current()

        # 範囲選択ダイアログでは3項目ともチェック済みで開く
        mtime_v = tk.BooleanVar(value=True)
        ctime_v = tk.BooleanVar(value=True)
        atime_v = tk.BooleanVar(value=True)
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
            text="決定する",
            command=on_ok,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=82,
            height=28,
            radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT)

        def _on_dlg_destroy(ev=None):
            if ev is not None and ev.widget is not dlg:
                return
            if prev_grab is not None:
                with contextlib.suppress(tk.TclError):
                    if prev_grab.winfo_exists():
                        prev_grab.grab_set()
                        prev_grab.lift()
                        prev_grab.focus_set()

        dlg.bind("<Return>", lambda _e: on_ok())
        dlg.bind("<Escape>", lambda _e: on_cancel())
        dlg.protocol("WM_DELETE_WINDOW", on_cancel)
        dlg.bind("<Destroy>", _on_dlg_destroy, add="+")

        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()
        self.root.wait_window(dlg)

        if not confirmed["ok"]:
            return None
        return bool(mtime_v.get()), bool(ctime_v.get()), bool(atime_v.get())

    def _on_toggle_preserve_dates_sidebar(self):
        if self._is_loading_ui:
            return
        if not self.preserve_dates_var.get():
            # 範囲選択は覚えておき、次回ONで選び直させない
            self._schedule_save_layout()
            self.status_msg_var.set(self._get_date_mode_summary())
            return

        if (
            self.preserve_mtime_var.get()
            or self.preserve_ctime_var.get()
            or self.preserve_atime_var.get()
        ):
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

    def _on_text_button_release(self, widget: tk.Text):
        self._is_dragging_selection = False
        pending = [(k, w) for (k, w) in self._pending_decorations if w == widget]
        for k, w in pending:
            self._pending_decorations.discard((k, w))
            self._schedule_text_decorations(k, w)
        with contextlib.suppress(tk.TclError):
            widget.tag_raise("sel")

    def _emoji_font_family(self) -> str | None:
        """絵文字グリフを持つフォント名（Meiryo UI等には新しい絵文字が無く空白になるため）"""
        cached = getattr(self, "_emoji_font_family_cache", False)
        if cached is not False:
            return cached
        family: str | None = None
        try:
            import tkinter.font as tkfont

            available = set(tkfont.families(self.root))
            for candidate in (
                "Segoe UI Emoji",
                "Noto Color Emoji",
                "Apple Color Emoji",
                "Segoe UI Symbol",
            ):
                if candidate in available:
                    family = candidate
                    break
        except Exception:
            family = None
        self._emoji_font_family_cache = family
        return family

    def _configure_text_graphical_tags(self, widget: tk.Text):
        emoji_font = self._emoji_font_family()
        if emoji_font:
            widget.tag_configure(
                "gfx_emoji",
                background="#fef3c7",
                foreground="#b45309",
                font=(emoji_font, getattr(self, "editor_font_size", 10)),
            )
        else:
            widget.tag_configure(
                "gfx_emoji",
                background="#fef3c7",
                foreground="#b45309",
            )
        widget.tag_configure(
            "gfx_ext_glyph",
            background="#fce7f3",
            foreground="#be185d",
            underline=True,
        )

    def _apply_graphical_glyphs_to_text(self, widget: tk.Text):
        self._configure_text_graphical_tags(widget)

        if not self.special_glyph_enabled:
            for tag in ("gfx_emoji", "gfx_ext_glyph"):
                widget.tag_remove(tag, "1.0", tk.END)
            self._last_glyph_spans.pop(id(widget), None)
            with contextlib.suppress(tk.TclError):
                widget.tag_raise("sel")
            return

        content = widget.get("1.0", "end-1c")
        if not content:
            for tag in ("gfx_emoji", "gfx_ext_glyph"):
                widget.tag_remove(tag, "1.0", tk.END)
            self._last_glyph_spans.pop(id(widget), None)
            with contextlib.suppress(tk.TclError):
                widget.tag_raise("sel")
            return

        # Tkの「行.列」インデックスは補助面文字（🥺等）を2単位で数えるため、
        # Pythonの文字位置をそのまま列にするとタグが絵文字の半分だけに付き、
        # 後続文字のタグもずれて絵文字が消えたように見える。
        # 「1.0+Nc」形式は文字単位で数えるので、こちらで範囲を作る。
        if len(content) > 200_000:
            return  # 巨大テキストの全走査でUIを止めない
        content = _normalize_surrogate_pairs(content)
        glyph_spans: list[tuple[str, str, str]] = []
        for offset, ch in enumerate(content):
            kind = is_graphical_special_char(ch)
            if kind:
                tag_name = "gfx_emoji" if kind == "emoji" else "gfx_ext_glyph"
                glyph_spans.append(
                    (tag_name, f"1.0+{offset}c", f"1.0+{offset + 1}c")
                )

        # スパンが前回と同じでも必ず付け直す。削除→同じ内容の再入力や
        # Undoではタグだけ消え、キャッシュ判定で付け直しを省略すると
        # 絵文字の強調（絵文字フォント）が失われて空白に見えるため。
        for tag in ("gfx_emoji", "gfx_ext_glyph"):
            widget.tag_remove(tag, "1.0", tk.END)
        for tag_name, s_idx, e_idx in glyph_spans:
            widget.tag_add(tag_name, s_idx, e_idx)
            widget.tag_raise(tag_name)
        self._last_glyph_spans[id(widget)] = (
            self.editor_font_size,
            tuple(glyph_spans),
        )

        with contextlib.suppress(tk.TclError):
            widget.tag_raise("sel")

    def _apply_syntax_highlight_to_text(self, widget: tk.Text, lang_override: str | None = None):
        lang = lang_override or self.syntax_language
        spec = self.active_syntax_specs.get(lang)
        rules = spec.get("rules", []) if (self.syntax_highlight_enabled and spec) else []

        known_tags: list[str] = []
        for s_obj in self.active_syntax_specs.values():
            for r in s_obj.get("rules", []):
                tname = "syn_" + re.sub(r"[^A-Za-z0-9_]", "_", r["name"]) + f"_{zlib.crc32(r['name'].encode()):08x}"
                if tname not in known_tags:
                    known_tags.append(tname)
        for r in rules:
            tname = "syn_" + re.sub(r"[^A-Za-z0-9_]", "_", r["name"]) + f"_{zlib.crc32(r['name'].encode()):08x}"
            if tname not in known_tags:
                known_tags.append(tname)

        content = widget.get("1.0", "end-1c")
        # 巨大テキストへの全ルール適用で UI が固まるのを避ける
        if len(content) > 200_000:
            rules = []
        if not content or not rules:
            if self._last_syntax_spans.pop(id(widget), None) is not None:
                for tname in known_tags:
                    widget.tag_remove(tname, "1.0", tk.END)
            with contextlib.suppress(tk.TclError):
                widget.tag_raise("sel")
            return

        matched_spans: list[tuple[str, str, str]] = []
        configured_rules: list[tuple[str, dict]] = []
        for rule in rules:
            tname = "syn_" + re.sub(r"[^A-Za-z0-9_]", "_", rule["name"]) + f"_{zlib.crc32(rule['name'].encode()):08x}"
            kw: dict = {}
            if "fg" in rule:
                kw["foreground"] = rule["fg"]
            if "bg" in rule:
                kw["background"] = rule["bg"]
            if rule.get("bold"):
                kw["font"] = ("Consolas", self.editor_font_size, "bold")
            configured_rules.append((tname, kw))

            grp_raw = rule.get("group", 0)
            grp = grp_raw if isinstance(grp_raw, int) and not isinstance(grp_raw, bool) else 0
            pattern = _compile_syntax_pattern(rule["pattern"])
            if pattern is None:
                continue
            if grp < 0 or grp > pattern.groups:
                continue

            for m in pattern.finditer(content):
                try:
                    start_off = m.start(grp)
                    end_off = m.end(grp)
                except IndexError:
                    break
                if start_off < 0 or end_off <= start_off:
                    continue
                matched_spans.append((tname, f"1.0+{start_off}c", f"1.0+{end_off}c"))

        # こちらも削除→再入力でタグだけ消える場合があるため毎回付け直す
        for tname in known_tags:
            widget.tag_remove(tname, "1.0", tk.END)
        for tname, kw in configured_rules:
            widget.tag_configure(tname, **kw)
        for tname, s_idx, e_idx in matched_spans:
            widget.tag_add(tname, s_idx, e_idx)
        for tname in known_tags:
            widget.tag_raise(tname)
        self._last_syntax_spans[id(widget)] = (
            self.syntax_highlight_enabled,
            lang,
            self.editor_font_size,
            tuple(matched_spans),
        )

        if self.special_glyph_enabled:
            for gfx_tag in ("gfx_emoji", "gfx_ext_glyph"):
                widget.tag_raise(gfx_tag)
        with contextlib.suppress(tk.TclError):
            widget.tag_raise("sel")

    def _schedule_text_decorations(self, key: str, widget: tk.Text):
        if getattr(self, "_is_dragging_selection", False):
            self._pending_decorations.add((key, widget))
            return
        if key in self._highlight_after_ids:
            with contextlib.suppress(tk.TclError):
                self.root.after_cancel(self._highlight_after_ids[key])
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
        with contextlib.suppress(tk.TclError):
            self.text_paned.sash_place(0, target_x, 0)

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
                    {"label": "選択中の行のチェックを外す", "accelerator": "Ctrl+Space", "command": self.ctx_uncheck_selected},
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
                    {"label": "複数ルールの連続置換...", "command": self.open_rules_dialog},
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
                    {"label": "ライセンスファイルを表示", "command": self.show_license_dialog},
                    {"type": "separator"},
                    {"label": "このアプリについて(A)", "command": self.show_about_dialog},
                ],
            ),
        ]

        self._help_menu_items = menus[-1][2]
        self._refresh_license_menu_item()
        self.custom_menubar = ModernMenuBar(
            self.root,
            menus=menus,
            on_before_open=self._on_menu_before_open,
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

    # シンプル表示: 隠す項目だけを pack_forget すると、再表示時に
    # 順序が末尾へ回ってしまう。そのため毎回「元の pack 順序で全項目を
    # 再配置してから選択項目だけ隠す」方式にしている。項目を追加したら
    # _advanced_sidebar_widgets への登録と順序保持を忘れないこと。
    # 隠した項目の値はそのまま有効なので、既定と違う条件が効いている
    # 場合はステータス欄で知らせる（見えない条件が効く事故の防止）。
    def _apply_beginner_simple_mode(self):
        """シンプル表示時は初心者が触らない設定項目をメイン画面から隠す。"""
        body = getattr(self, "_sidebar_body", None)
        advanced = getattr(self, "_advanced_sidebar_widgets", {})
        if body is None or not advanced:
            return
        if not hasattr(self, "_sidebar_pack_order"):
            self._sidebar_pack_order = [
                (w, {k: v for k, v in w.pack_info().items() if k != "in"})
                for w in body.pack_slaves()
            ]
        for w, _info in self._sidebar_pack_order:
            with contextlib.suppress(tk.TclError):
                w.pack_forget()
        for w, info in self._sidebar_pack_order:
            with contextlib.suppress(tk.TclError):
                w.pack(**info)
        if self.beginner_simple_mode:
            hidden = getattr(self, "beginner_hidden_items", set())
            for key, widgets in advanced.items():
                if key in hidden:
                    for w in widgets:
                        with contextlib.suppress(tk.TclError):
                            w.pack_forget()
            active = []
            if "filter" in hidden and self.filter_var.get() != self.DEFAULT_FILTER:
                active.append("ファイル名フィルタ")
            if "exclude" in hidden and self.exclude_var.get() != self.DEFAULT_EXCLUDE:
                active.append("除外パターン")
            if "encoding" in hidden and self.encoding_var.get() != self.DEFAULT_ENCODING:
                active.append("文字コード")
            if "newline" in hidden and self.newline_var.get() != self.DEFAULT_NEWLINE:
                active.append("改行コード")
            if "dates" in hidden and self.preserve_dates_var.get():
                active.append("日付保持")
            if active:
                self._simple_notice_shown = True
                self.status_msg_var.set(
                    "シンプル表示中ですが、次の条件が有効です：" + "、".join(active)
                )
            elif getattr(self, "_simple_notice_shown", False):
                self._simple_notice_shown = False
                self.status_msg_var.set("")
        elif getattr(self, "_simple_notice_shown", False):
            self._simple_notice_shown = False
            self.status_msg_var.set("")

    def _warn_entity_risk_if_enabled(self):
        """既に有効な状態で起動した場合も一度だけリスク警告を出す。"""
        if not getattr(self, "entity_convert_enabled", False):
            return
        if self._get_setting("entity_risk_warned", "0") == "1":
            return
        agreed, closed_x = ModernDialog.ask_yes_no_ex(
            self.root,
            "【ご注意】特殊文字の変換について",
            "特殊文字を実体参照へ変換する機能が有効になっています。\n"
            "この変換は実験的な機能であり、誤変換や予期しない\n"
            "書き換えにつながる危険性があります。\n\n"
            "このまま有効にして使いますか？",
            confirm_text="有効のまま使う",
            cancel_text="無効にする",
            kind="warning",
        )
        if closed_x:
            return
        self._set_setting("entity_risk_warned", "1")
        if not agreed:
            self.entity_convert_enabled = False
            self._save_all_ui_state_now()
            self.status_msg_var.set("特殊文字の変換機能を無効にしました")

    def _refresh_beginner_badges(self):
        for badge in self._help_badges:
            with contextlib.suppress(tk.TclError):
                if not badge.winfo_exists():
                    continue
                if self.beginner_mode:
                    badge.pack(side=tk.RIGHT)
                else:
                    badge.pack_forget()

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
            with contextlib.suppress(tk.TclError):
                if banner.winfo_exists():
                    banner.destroy()
        self._demo_banner = None
        if self._is_ui_alive():
            with contextlib.suppress(tk.TclError):
                self.root.update_idletasks()

    @staticmethod
    def _remove_readonly_and_rmtree(target_dir: str):
        if not target_dir or not os.path.lexists(target_dir):
            return
        # リンク／ジャンクション先やルート・ホーム等の重要パスは再帰削除しない
        if os.path.islink(target_dir):
            with contextlib.suppress(OSError):
                os.unlink(target_dir)
            return
        is_junction = getattr(os.path, "isjunction", None)
        if callable(is_junction) and is_junction(target_dir):
            with contextlib.suppress(OSError):
                os.rmdir(target_dir)
            return
        real_target = os.path.realpath(os.path.abspath(target_dir))
        protected = {
            os.path.normcase(os.path.realpath(os.path.abspath(p)))
            for p in (os.path.expanduser("~"), tempfile.gettempdir(), os.getcwd())
            if p
        }
        if (
            os.path.normcase(real_target) in protected
            or os.path.dirname(real_target) == real_target
        ):
            return

        def _handle_remove_readonly(func, path, _exc_info):
            try:
                os.chmod(path, 0o700)
                func(path)
            except OSError:
                pass

        shutil.rmtree(target_dir, onerror=_handle_remove_readonly)

    def _clear_demo_screen_state(self, demo_preset_name: str | None = None):
        self._hide_demo_banner()
        if demo_preset_name:
            prev_preset = getattr(self, "_demo_prev_preset", None)
            self._demo_prev_preset = None
            with contextlib.suppress(Exception):
                if prev_preset:
                    # レクチャー開始前からあった同名プリセットを復元する
                    self._save_preset_to_db(
                        demo_preset_name,
                        prev_preset.get("before_text", ""),
                        prev_preset.get("after_text", ""),
                        preserve_dates=bool(prev_preset.get("preserve_dates")),
                        preserve_mtime=bool(prev_preset.get("preserve_mtime")),
                        preserve_ctime=bool(prev_preset.get("preserve_ctime")),
                        preserve_atime=bool(prev_preset.get("preserve_atime")),
                    )
                else:
                    self._delete_preset_from_db(demo_preset_name)
        with contextlib.suppress(tk.TclError):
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
        self.lecture.cleanup_all()
        self.status_msg_var.set("レクチャーモードを終了し、画面表示・バックアップ・練習データを片付けました")

    def _open_demo_backup_restore_dialog(
        self,
        demo_bk_dir: str,
        parent_dlg: tk.Toplevel,
        sample_dir: str | None = None,
    ):
        os.makedirs(demo_bk_dir, exist_ok=True)
        generations: list[str] = [
            os.path.join(demo_bk_dir, d)
            for d in os.listdir(demo_bk_dir)
            if self._is_backup_managed_folder_name(d)
            and os.path.isdir(os.path.join(demo_bk_dir, d))
        ]
        if not generations and sample_dir:
            gen_path = self.lecture.ensure_backup_generation(sample_dir, demo_bk_dir)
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
        apply_titlebar_color(dlg, self.BG_CARD)

        prev_grab = None
        with contextlib.suppress(tk.TclError):
            prev_grab = parent_dlg.grab_current()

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

        pairs: list[tuple[str, str]] = []

        def refresh_demo_pairs(_e=None):
            nonlocal pairs
            sel = lb.curselection()
            idx = int(sel[0]) if sel and 0 <= sel[0] < len(generations) else 0
            pairs = self._collect_backup_restore_entries(generations[idx])
            file_lb.delete(0, tk.END)
            for _, dst_p in pairs:
                file_lb.insert(tk.END, dst_p)
            if pairs:
                file_lb.selection_set(0, tk.END)

        lb.bind("<<ListboxSelect>>", refresh_demo_pairs)
        lb.selection_set(0)
        refresh_demo_pairs()

        def do_demo_restore():
            picked = list(file_lb.curselection())
            if not picked:
                ModernDialog.show_warning(
                    dlg, "確認", "復元するファイルを選択してください。"
                )
                return
            target_pairs = [pairs[i] for i in picked if 0 <= i < len(pairs)]
            restored_paths: list[str] = []
            failed: list[str] = []
            for src_f, dst_f in target_pairs:
                try:
                    if os.path.islink(dst_f):
                        failed.append(f"{dst_f}: シンボリックリンクのためスキップ")
                        continue
                    if os.path.isfile(src_f):
                        _copy_file_atomic(src_f, dst_f)
                        restored_paths.append(dst_f)
                except OSError as exc:
                    failed.append(f"{dst_f}: {exc}")
            if failed:
                ModernDialog.show_warning(
                    dlg,
                    "復元エラー",
                    "一部のファイルを復元できませんでした。\n\n" + "\n".join(failed[:8]),
                )
                if not restored_paths:
                    return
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

        def _on_restore_destroy(ev=None):
            if ev is not None and ev.widget is not dlg:
                return
            if prev_grab is not None:
                with contextlib.suppress(tk.TclError):
                    if prev_grab.winfo_exists():
                        prev_grab.grab_set()
                        prev_grab.lift()
                        prev_grab.focus_set()

        dlg.bind("<Destroy>", _on_restore_destroy, add="+")

        dlg.update_idletasks()
        px = parent_dlg.winfo_rootx() + (parent_dlg.winfo_width() - dlg.winfo_width()) // 2
        py = parent_dlg.winfo_rooty() + (parent_dlg.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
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
                kind="warning",
            )
            if not proceed:
                return

        sample_dir, demo_bk_dir = self.lecture.prepare_workspace()
        search_sample = self.lecture.search_sample
        replace_sample = self.lecture.replace_sample
        demo_preset_name = self.lecture.preset_name
        # 同名の既存プリセットがあれば退避し、終了時に復元する
        self._demo_prev_preset = next(
            (dict(p) for p in self._get_presets() if p.get("name") == demo_preset_name),
            None,
        )

        dlg = tk.Toplevel(self.root)
        dlg.title("レクチャーモード - 機能網羅ガイド")
        dlg.geometry("590x400")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        apply_titlebar_color(dlg, self.BG_CARD)

        step_idx = {"cur": 0}

        steps = [
            (
                "STEP 1 / 9：練習環境と検索・置換条件の入力",
                "パソコンの既存ファイルを傷つけないよう、一時フォルダに練習用HTMLを作成しました。\n\n"
                f"・練習フォルダ: {sample_dir}\n"
                f"・バックアップ先: {demo_bk_dir}\n"
                f"・検索テキスト: 「{search_sample}」\n"
                f"・置換後テキスト: 「{replace_sample}」\n\n"
                "「次へ」を押すと、左側の条件欄と右側のテキスト欄にサンプルが入力されます。",
                "左側「検索対象と条件」と右側「置換テキストの編集」にサンプル条件を入力しました。",
            ),
            (
                "STEP 2 / 9：プリセット保存・読込の体験",
                "よく使う検索・置換テキストの組み合わせは「プリセット」として保存できます。\n\n"
                f"「次へ」を押すと、プリセット「{demo_preset_name}」を保存し、\n"
                "一度テキスト欄を空にしてからプリセットを再読込する動きを体験できます。",
                f"プリセット「{demo_preset_name}」の保存と再読込を体験しました。",
            ),
            (
                "STEP 3 / 9：対象ファイルの検索（サブフォルダ・除外反映）",
                "「次へ」を押すと、対象フォルダとサブフォルダ（pages/about.html）から\n"
                "一致ファイルを抽出し、除外フォルダ（node_modules/ignored.html）を省いた\n"
                "結果を下の「抽出ファイル一覧」に表示します。",
                "抽出ファイル一覧に一致ファイルが表示されました（node_modules は除外）。",
            ),
            (
                "STEP 4 / 9：置換前プレビューで差分を確認",
                "書き換える前に「置換前プレビュー」で変更箇所を確認できます。\n\n"
                "「次へ」を押すと差分プレビュー画面が開きます。\n"
                "赤（削除/置換前）と緑（追加/置換後）の表示を確認して閉じてください。",
                "置換前プレビュー画面で変更前後の差分を確認しました。",
            ),
            (
                "STEP 5 / 9：バックアップ作成と一括置換の実行",
                "「次へ」を押すと、元ファイルをバックアップフォルダへ保存したうえで\n"
                "一括置換を実行します。一覧の「状態」が「置換済」に変わります。",
                "バックアップを保存し、一括置換を実行しました（一覧が「置換済」に更新）。",
            ),
            (
                "STEP 6 / 9：バックアップからの復元を体験",
                "間違えて置換してしまった場合でも、バックアップから元の状態へ戻せます。\n\n"
                "「次へ」を押すと専用の復元ダイアログが開きます。\n"
                "「選択ファイルを復元」を押して、元に戻す操作を体験してください。",
                "バックアップ復元ダイアログで元ファイルを復元しました。",
            ),
            (
                "STEP 7 / 9：正規表現・実体参照変換・設定タブ",
                "設定画面では、正規表現（検索のみ／置換後のみ／両方）や、\n"
                "©などの機種依存文字を実体参照へ変換する機能を切り替えられます。\n\n"
                "設定項目は上部のタブ（表示／検索・置換／保存・履歴／\n"
                "バックアップ・連携）で切り替えます。\n"
                "変換確認は毎回表示され、止めたい場合だけチェックを入れて選択を覚えさせることもできます。",
                "設定タブと正規表現・実体参照変換の場所を確認しました。",
            ),
            (
                "STEP 8 / 9：ドラッグ＆ドロップ・履歴・外部エディタ",
                "フォルダやファイルを画面へドラッグ＆ドロップすると、対象フォルダ指定や\n"
                "一覧追加、テキスト読込ができます。\n\n"
                "入力履歴は右クリックメニューから読み込め、一括削除もできます。\n"
                "一覧のファイルをダブルクリックすると、設定した外部エディタで開けます。",
                "D&D・履歴・外部エディタ連携の概要を確認しました。",
            ),
            (
                "STEP 9 / 9：レクチャーモードの終了",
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
            if dlg.winfo_exists():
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
                self.open_replace_preview_dialog(
                    proceed_to_replace=False, allow_replace_action=False, parent_win=dlg
                )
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
                        if cnt > 0 and self.lecture.backup_dir:
                            rel_p = self._compute_backup_relative_path(fp, base_root=sample_dir)
                            saved_root = self._create_backup_if_enabled(
                                fp,
                                run_name,
                                base_root=sample_dir,
                                backup_root_override=self.lecture.backup_dir,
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
                if self.lecture.backup_dir:
                    created_gen_dir = os.path.join(self.lecture.backup_dir, run_name)
                    self.lecture.created_backup_dirs.append(created_gen_dir)
                if backed_records and self.lecture.backup_dir:
                    self._write_backup_metadata(
                        run_folder_name=run_name,
                        search_root=sample_dir,
                        search_str=search_sample,
                        replace_str=replace_sample,
                        backed_up_records=backed_records,
                        stopped=False,
                        memo="レクチャーモード練習バックアップ",
                        backup_root_override=self.lecture.backup_dir,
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
                )
                self._show_demo_banner(steps[5][0], steps[5][2], finish_and_cleanup_demo)
                self.status_msg_var.set("レクチャーSTEP 6: バックアップ復元を体験しました")
            elif idx in (6, 7):
                self._show_demo_banner(steps[idx][0], steps[idx][2], finish_and_cleanup_demo)
                self.status_msg_var.set(f"レクチャーSTEP {idx + 1}: 概要を確認しました")
            elif idx == 8:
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
        dlg.deiconify()
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()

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

        filter_lbl_row = self._adv_filter_lbl = tk.Frame(left_body, bg=self.BG_CARD)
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

        ex_lbl_row = self._adv_exclude_lbl = tk.Frame(left_body, bg=self.BG_CARD)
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

        enc_lbl_row = self._adv_encoding_lbl = tk.Frame(left_body, bg=self.BG_CARD)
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

        nl_lbl_row = self._adv_newline_lbl = tk.Frame(left_body, bg=self.BG_CARD)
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

        dates_row = self._adv_dates_row = tk.Frame(left_body, bg=self.BG_CARD)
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
        self._sidebar_body = left_body
        self._advanced_sidebar_widgets = {
            "filter": [self._adv_filter_lbl, self.filter_field],
            "exclude": [self._adv_exclude_lbl, self.exclude_field],
            "encoding": [self._adv_encoding_lbl, self.enc_field],
            "newline": [self._adv_newline_lbl, self.nl_field],
            "dates": [self._adv_dates_row],
        }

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
            with contextlib.suppress(tk.TclError):
                self.root.after_cancel(self.anim_after_id)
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
        self.after_text.bind(
            "<KeyRelease>",
            lambda _e: self._schedule_editor_input_check("after", self.after_text),
            add="+",
        )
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
                self._schedule_editor_input_check("before", self.before_text)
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
                self._schedule_editor_input_check("after", self.after_text)
        except tk.TclError:
            pass
        finally:
            self._in_after_mod = False

    def _reset_editor_input_snapshots(self):
        for key, widget in (
            ("before", getattr(self, "before_text", None)),
            ("after", getattr(self, "after_text", None)),
        ):
            if isinstance(widget, tk.Text):
                with contextlib.suppress(tk.TclError):
                    self._editor_prev_content[key] = _normalize_surrogate_pairs(
                        widget.get("1.0", "end-1c")
                    )

    def _schedule_editor_input_check(self, key: str, widget: tk.Text):
        """IME確定・絵文字パネル等の入力を、入力が落ち着いてから確認する。

        変換候補の選択中（未確定）に割り込むとIMEが壊れるため、変更が
        止まってから差分を見る。貼り付けは専用処理が確認するので除く。
        """
        if getattr(self, "_editor_input_suppress", 0) or getattr(
            self, "_is_loading_ui", False
        ):
            with contextlib.suppress(tk.TclError):
                self._editor_prev_content[key] = _normalize_surrogate_pairs(
                    widget.get("1.0", "end-1c")
                )
            return
        prev_id = self._editor_input_after_ids.pop(key, None)
        if prev_id is not None:
            with contextlib.suppress(tk.TclError):
                self.root.after_cancel(prev_id)
        after_id = self._safe_ui_after(
            500, self._check_editor_input, key, widget
        )
        if after_id is not None:
            self._editor_input_after_ids[key] = after_id

    # Windows IME の未確定文字列がある間は入力監視を割り込ませない。
    # 確定前の文字列を差分として拾うと、変換候補選択中に確認ダイアログが
    # 出て入力が壊れる。imm32 の ImmGetCompositionStringW で未確定の
    # 有無だけを見ており、内容自体は取得しない。
    def _ime_is_composing(self, widget: tk.Text) -> bool:
        """Windows IMEの未確定文字列があるか（変換候補選択中に割り込まないため）"""
        if sys.platform != "win32":
            return False
        try:
            imm32 = ctypes.windll.imm32
            hwnd = widget.winfo_id()
            himc = imm32.ImmGetContext(hwnd)
            if not himc:
                return False
            try:
                # GCS_COMPSTR = 0x0008（未確定文字列のバイト長）
                length = imm32.ImmGetCompositionStringW(himc, 0x0008, None, 0)
                return bool(length and length > 0)
            finally:
                imm32.ImmReleaseContext(hwnd, himc)
        except Exception:
            return False

    # IME確定は <<Modified>> / <KeyRelease> が届かない経路があるため、
    # イベント駆動に加えて定期確認（ポーリング）でも差分を拾う。
    # 巨大テキストでは差分計算自体が重いので対象外にしている。
    def _poll_editor_input(self):
        """IME確定入力の取りこぼし防止に、内容差分を定期確認する。

        Windows IMEで予測変換をEnter確定した場合、Tkの<<Modified>>が
        届かず入力を見逃すことがある。未確定文字列がある間は触らない。
        """
        try:
            self._poll_editor_input_once()
        finally:
            if self._is_ui_alive():
                with contextlib.suppress(tk.TclError):
                    self.root.after(700, self._poll_editor_input)

    def _poll_editor_input_once(self):
        if (
            getattr(self, "_is_loading_ui", False)
            or getattr(self, "_editor_input_suppress", 0)
            or getattr(self, "_in_entity_prompt", False)
            or not self.entity_convert_enabled
        ):
            return
        widget = getattr(self, "after_text", None)
        if not isinstance(widget, tk.Text):
            return
        try:
            if not widget.winfo_exists():
                return
            focus = self.root.focus_get()
            if focus is not None and focus not in (
                widget,
                getattr(self, "before_text", None),
                self.root,
            ):
                return
            # 巨大テキストの全取得を繰り返さない（通常の変更通知経路に任せる）
            char_count = widget.count("1.0", "end-1c", "chars")
            if char_count and int(char_count[0]) > 200_000:
                return
            cur = _normalize_surrogate_pairs(widget.get("1.0", "end-1c"))
        except (tk.TclError, TypeError, ValueError, IndexError):
            return
        if cur == self._editor_prev_content.get("after"):
            return
        if self._ime_is_composing(widget):
            return
        self._check_editor_input("after", widget)

    # 入力監視の要: 前回スナップショットとの差分から「今回入った部分」
    # だけを取り出し、機種依存文字があれば変換確認を出す。
    # 注意: クリック時に記録した貼り付け用コンテキストで見送り判定を
    # すると、クリック→IME入力という普通の流れを永久に見逃す
    # （過去に実際に起きた不具合）。貼り付け時は専用処理が先に確認し、
    # 確認中は _in_entity_prompt で待つため二重確認にはならない。
    def _check_editor_input(self, key: str, widget: tk.Text):
        self._editor_input_after_ids.pop(key, None)
        if getattr(self, "_in_entity_prompt", False):
            # 貼り付け変換の確認中。終わってから改めて見る
            self._schedule_editor_input_check(key, widget)
            return
        try:
            if not widget.winfo_exists():
                return
            cur_raw = widget.get("1.0", "end-1c")
        except tk.TclError:
            return
        cur = _normalize_surrogate_pairs(cur_raw)
        prev = self._editor_prev_content.get(key)
        if prev is None:
            self._editor_prev_content[key] = cur
            return

        # サロゲートペアで入った絵文字を1文字へ結合して保持する
        if cur != cur_raw:
            try:
                cursor_off = len(
                    _normalize_surrogate_pairs(widget.get("1.0", tk.INSERT))
                )
            except tk.TclError:
                cursor_off = len(cur)
            self._editor_input_suppress += 1
            try:
                widget.delete("1.0", tk.END)
                widget.insert("1.0", cur)
                widget.mark_set(tk.INSERT, f"1.0+{cursor_off}c")
                widget.see(tk.INSERT)
            except tk.TclError:
                pass
            finally:
                self._editor_input_suppress -= 1
            self._schedule_save_texts()
            self._apply_text_decorations_all()

        # 前回との差分から、今回入った部分だけを取り出す
        limit = min(len(prev), len(cur))
        prefix = 0
        while prefix < limit and prev[prefix] == cur[prefix]:
            prefix += 1
        suffix = 0
        while (
            suffix < limit - prefix
            and prev[len(prev) - 1 - suffix] == cur[len(cur) - 1 - suffix]
        ):
            suffix += 1
        inserted = cur[prefix : len(cur) - suffix if suffix else len(cur)]
        self._editor_prev_content[key] = cur

        if key != "after" or not inserted or len(inserted) > 1000:
            return
        # 注意: _paste_context はクリック時にも記録されるため、残っている
        # ことを理由に見送るとIME確定入力を永久に見逃す。貼り付け時は
        # 専用処理が先に確認し、確認中は _in_entity_prompt で待つので、
        # ここでは見送らない。
        if not self.entity_convert_enabled:
            return
        if not find_machine_dependent_chars(inserted):
            return

        start_idx = f"1.0+{prefix}c"
        end_idx = f"1.0+{prefix + len(inserted)}c"
        try:
            if widget.get(start_idx, end_idx) != inserted:
                return
        except tk.TclError:
            return
        self._in_entity_prompt = True
        try:
            converted = self._maybe_convert_dependent_entities(
                inserted, "入力された置換後テキスト"
            )
            if converted != inserted:
                self._editor_input_suppress += 1
                try:
                    widget.delete(start_idx, end_idx)
                    widget.insert(start_idx, converted)
                    widget.mark_set(
                        tk.INSERT, f"1.0+{prefix + len(converted)}c"
                    )
                finally:
                    self._editor_input_suppress -= 1
                self._editor_prev_content[key] = _normalize_surrogate_pairs(
                    widget.get("1.0", "end-1c")
                )
                self._schedule_save_texts()
                self._refresh_undo_redo_buttons()
                self._apply_text_decorations_all()
                self.status_msg_var.set(
                    "入力された置換後テキストの該当文字を変換しました"
                )
        finally:
            self._in_entity_prompt = False

    def _refresh_undo_redo_buttons(self):
        if not hasattr(self, "btn_undo") or not hasattr(self, "btn_redo"):
            return
        w = self._get_active_editable_widget()
        target = w if isinstance(w, tk.Text) else self.before_text

        can_undo = False
        with contextlib.suppress(tk.TclError):
            can_undo = bool(int(target.tk.call(target._w, "edit", "canundo")))

        can_redo = False
        with contextlib.suppress(tk.TclError):
            can_redo = bool(int(target.tk.call(target._w, "edit", "canredo")))

        self.btn_undo.set_state(tk.NORMAL if can_undo else tk.DISABLED)
        self.btn_redo.set_state(tk.NORMAL if can_redo else tk.DISABLED)

    def _on_tree_geometry_changed(self, event):
        last_w = getattr(self, "_last_tree_width", None)
        if last_w is None or abs(event.width - last_w) >= 4:
            self._last_tree_width = event.width
            self._auto_fit_column_widths()
        self._safe_ui_after(0, self._update_column_dividers)
        self._safe_ui_after(10, self._refresh_tree_scrollbars)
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
            inactiveselectbackground="#bfdbfe",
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
            with contextlib.suppress(tk.TclError):
                div.destroy()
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
        if getattr(self, "_sequential_rules_active", False):
            ModernDialog.show_warning(self.root, "確認", "連続置換の実行中は開けません。")
            return
        dlg = tk.Toplevel(self.root)
        dlg.title("表示項目の調整")
        dlg.geometry("350x330")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        apply_titlebar_color(dlg, self.BG_CARD)

        prev_grab = None
        with contextlib.suppress(tk.TclError):
            prev_grab = self.root.grab_current()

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
            text="適用する",
            command=apply_and_close,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=76,
            height=28,
            radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT)

        def _on_dlg_destroy(ev=None):
            if ev is not None and ev.widget is not dlg:
                return
            if prev_grab is not None:
                with contextlib.suppress(tk.TclError):
                    if prev_grab.winfo_exists():
                        prev_grab.grab_set()
                        prev_grab.lift()
                        prev_grab.focus_set()

        dlg.bind("<Destroy>", _on_dlg_destroy, add="+")
        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()

    def _refresh_row_stripes(self):
        for idx, item_id in enumerate(self.tree.get_children()):
            tag = "evenrow" if idx % 2 == 0 else "oddrow"
            self.tree.item(item_id, tags=(tag,))

    def swap_search_replace_texts(self):
        if getattr(self, "_sequential_rules_active", False):
            ModernDialog.show_warning(self.root, "確認", "連続置換の実行中はこの操作はできません。")
            return
        b_val = self.before_text.get("1.0", "end-1c")
        a_val = self.after_text.get("1.0", "end-1c")
        if not b_val and not a_val:
            return
        self.before_text.delete("1.0", tk.END)
        self.before_text.insert("1.0", a_val)
        self.after_text.delete("1.0", tk.END)
        self.after_text.insert("1.0", b_val)
        self._reset_editor_input_snapshots()
        self._schedule_save_texts()
        self._refresh_undo_redo_buttons()
        self._apply_text_decorations_all()
        self.status_msg_var.set("検索テキストと置換後テキストを入れ替えました")

    def _on_any_key_for_paren(self, event):
        # 括弧文字も含めウィジェット既定の入力処理・Undo境界に委ねる
        return None

    def _trigger_text_decorations_after_input(self, widget: tk.Misc):
        if widget == self.before_text:
            self._schedule_text_decorations("before", self.before_text)
            self._schedule_save_texts()
        elif widget == self.after_text:
            self._schedule_text_decorations("after", self.after_text)
            self._schedule_save_texts()

    def _on_text_button_press(self, widget: tk.Text):
        self._is_dragging_selection = True
        self._capture_paste_context(widget)

    def _toggle_editor_focus(self, _event=None):
        """Ctrl+Tabで検索するテキスト⇔置き換えるテキストのフォーカスを切り替える。"""
        try:
            focused = self.root.focus_get()
        except tk.TclError:
            focused = None
        target = self.after_text if focused is self.before_text else self.before_text
        with contextlib.suppress(tk.TclError):
            target.focus_set()
        self.status_msg_var.set(
            "置き換えるテキストにフォーカスしました（Ctrl+Tabで切替）"
            if target is self.after_text
            else "検索するテキストにフォーカスしました（Ctrl+Tabで切替）"
        )
        return "break"

    def _capture_paste_context(self, widget: tk.Text):
        try:
            if not widget.winfo_exists():
                return
            current_all = widget.get("1.0", "end-1c")
            prev_len = len(current_all)
            if widget.tag_ranges(tk.SEL):
                start_idx = widget.index(tk.SEL_FIRST)
                deleted_len = len(widget.get(tk.SEL_FIRST, tk.SEL_LAST))
            else:
                start_idx = widget.index(tk.INSERT)
                deleted_len = 0
        except tk.TclError:
            start_idx = None
            prev_len = 0
            deleted_len = 0
            current_all = ""

        clip_text = ""
        with contextlib.suppress(tk.TclError):
            clip_text = self.root.clipboard_get()
        norm_clip = (
            clip_text.replace("\r\n", "\n").replace("\r", "\n")
            if isinstance(clip_text, str)
            else ""
        )

        widget._paste_context = {
            "start_idx": start_idx,
            "prev_text": current_all,
            "prev_len": prev_len,
            "deleted_len": deleted_len,
            "clip_len": len(norm_clip),
            "clip_text": norm_clip,
        }

    def _bind_shortcuts_and_context_menus(self):
        editable_widgets = [
            self.before_text,
            self.after_text,
            self.dir_field.entry,
            self.filter_field.entry,
            self.exclude_field.entry,
        ]
        for widget in editable_widgets:
            with contextlib.suppress(tk.TclError):
                widget.configure(state=tk.NORMAL)
            widget.bind("<Button-3>", self._show_text_context_menu)
            widget.bind(
                "<FocusIn>",
                lambda e, w=widget: setattr(self, "_last_editable_widget", w),
                add="+",
            )
            if isinstance(widget, tk.Text):
                widget.bind(
                    "<ButtonPress-1>",
                    lambda _e, w=widget: self._on_text_button_press(w),
                    add="+",
                )
                widget.bind(
                    "<ButtonRelease-1>",
                    lambda _e, w=widget: self._on_text_button_release(w),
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

            def _on_before_paste_key(_e, w=widget):
                if isinstance(w, tk.Text):
                    self._capture_paste_context(w)
                return None

            def _on_paste_event(_e, w=widget):
                if isinstance(w, tk.Text):
                    # ウィジェット側の <<Paste>> は Text クラス側の貼り付け処理より
                    # 先に実行されるため、ここで貼り付け前の状態を毎回記録する。
                    # （クリック時などの古い記録を使わない）
                    self._capture_paste_context(w)

                def _after_paste():
                    self._trigger_text_decorations_after_input(w)
                    if w == self.after_text:
                        self._maybe_convert_pasted_range_entities(
                            self.after_text, "貼り付けられた置換後テキスト"
                        )

                self._safe_ui_after(15, _after_paste)

            # 注意: 同じウィジェットに <Control-v> を直接バインドすると、
            # より具体的な物理イベント側が優先され、<<Paste>> 側の
            # _on_paste_event が Ctrl+V 時に実行されなくなる。
            # 貼り付け前の状態記録は _on_paste_event 内で行うため、
            # ここでは <<Paste>> のみをバインドする。
            widget.bind("<<Paste>>", _on_paste_event, add="+")

        self.root.bind("<Control-n>", lambda e: self.new_process())
        self.root.bind("<Control-s>", lambda e: self.save_log())
        self.root.bind("<Control-Tab>", self._toggle_editor_focus)
        self.root.bind("<Control-Shift-Tab>", self._toggle_editor_focus)
        self.root.bind("<Control-ISO_Left_Tab>", self._toggle_editor_focus)
        for _editor in (self.before_text, self.after_text):
            _editor.bind("<Control-Tab>", self._toggle_editor_focus)
            _editor.bind("<Control-Shift-Tab>", self._toggle_editor_focus)
            _editor.bind("<Control-ISO_Left_Tab>", self._toggle_editor_focus)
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

    def _maybe_convert_pasted_range_entities(
        self, widget: tk.Text, context_label: str, _retry: int = 0
    ):
        if getattr(self, "_in_entity_prompt", False):
            return
        if not self.entity_convert_enabled or not self._is_ui_alive():
            return

        ctx = getattr(widget, "_paste_context", None)
        if not isinstance(ctx, dict):
            return

        prev_text = ctx.get("prev_text", "")
        start_idx = ctx.get("start_idx")
        prev_len = int(ctx.get("prev_len", 0) or 0)
        deleted_len = int(ctx.get("deleted_len", 0) or 0)
        clip_len = int(ctx.get("clip_len", 0) or 0)

        try:
            if not widget.winfo_exists():
                return
            cur_text = widget.get("1.0", "end-1c")
        except tk.TclError:
            return

        # まだテキストが反映されていない場合は次tickで再確認（上限付き。
        # 同一文字列の貼り付け等で無限に待ち続け、後日の手入力を誤認しないため）
        if cur_text == prev_text and clip_len > 0:
            if _retry >= 10:
                widget._paste_context = None
                return
            self._safe_ui_after(
                20,
                lambda: self._maybe_convert_pasted_range_entities(
                    widget, context_label, _retry + 1
                ),
            )
            return

        widget._paste_context = None

        pasted_text = ""
        replace_start_idx: str | None = None
        replace_end_idx: str | None = None

        clip_text = ctx.get("clip_text", "")
        if start_idx and isinstance(clip_text, str) and clip_text:
            try:
                end_candidate = widget.index(f"{start_idx} + {len(clip_text)}c")
                if widget.get(start_idx, end_candidate) == clip_text:
                    pasted_text = clip_text
                    replace_start_idx = start_idx
                    replace_end_idx = end_candidate
            except tk.TclError:
                pass

        # 範囲を確定できない場合は推定で書き換えず、変換自体を見送る
        if not pasted_text or not replace_start_idx or not replace_end_idx:
            self._reset_editor_input_snapshots()
            return
        if not find_machine_dependent_chars(pasted_text):
            self._reset_editor_input_snapshots()
            return

        self._in_entity_prompt = True
        try:
            converted = self._maybe_convert_dependent_entities(pasted_text, context_label)
            if converted != pasted_text:
                widget.delete(replace_start_idx, replace_end_idx)
                widget.insert(replace_start_idx, converted)
                self._schedule_save_texts()
                self._refresh_undo_redo_buttons()
                self._apply_text_decorations_all()
                mode_lbl = (
                    "文字実体参照"
                    if (
                        self.named_entities_json_path
                        and entity_mode_to_key(self.entity_convert_mode) == ENTITY_MODE_NAMED
                    )
                    else "数値文字参照"
                )
                self.status_msg_var.set(f"{context_label}の該当文字を{mode_lbl}へ変換しました")
        finally:
            self._in_entity_prompt = False
            self._reset_editor_input_snapshots()

    def _maybe_convert_dependent_entities(
        self, text: str, context_label: str, parent_win: tk.Misc | None = None
    ) -> str:
        if not self.entity_convert_enabled or not text:
            return text
        found = find_machine_dependent_chars(text)
        if not found:
            return text
        # 一度断っても次回は必ず確認する（無言で変換／無変換が続く危険を避ける）。
        # 確認を止めるのは、ダイアログのチェックを入れた場合だけ。
        if getattr(self, "entity_prompt_dismissed", False):
            if not self.entity_prompt_choice:
                return text
            prefer_named_saved = bool(
                self.named_entities_json_path
                and entity_mode_to_key(self.entity_convert_mode) == ENTITY_MODE_NAMED
            )
            return convert_dependent_chars_to_entities(
                text,
                found,
                named_map=self.named_entity_map if prefer_named_saved else {},
                prefer_named=prefer_named_saved,
            )

        prefer_named = bool(
            self.named_entities_json_path
            and entity_mode_to_key(self.entity_convert_mode) == ENTITY_MODE_NAMED
        )
        active_map = self.named_entity_map if prefer_named else {}

        if prefer_named:
            dlg_title = "特殊文字の変換確認"
            conv_noun = "文字実体参照"
            btn_confirm = "文字実体参照に変換"
        else:
            dlg_title = "特殊文字の変換確認"
            conv_noun = "数値文字参照"
            btn_confirm = "数値文字参照に変換"

        host = parent_win or self.root
        sample_disp = "、".join(
            f"「{ch}」(U+{ord(ch):04X} -> {_char_to_entity_reference(ch, active_map, prefer_named=prefer_named)})"
            for ch in found[:8]
        )
        more_note = f"\n（ほか {len(found) - 8} 文字）" if len(found) > 8 else ""
        should_convert, dont_show_again = ModernDialog.ask_yes_no_with_checkbox(
            host,
            dlg_title,
            f"{context_label}に特殊文字（機種依存文字）が含まれています。\n"
            f"{conv_noun}へ変換しますか？\n\n"
            f"※ 変換すると元の文字が参照表記に変わり、表示や\n"
            f"   検索文字列の一致に影響する場合があります。\n\n"
            f"該当文字:\n{sample_disp}{more_note}",
            confirm_text=btn_confirm,
            cancel_text="変換しない",
            variant="primary",
            checkbox_text=f"次回から、特殊文字を{conv_noun}へ変換するか確認しない（この選択を適用）",
        )
        if dont_show_again:
            self.entity_prompt_dismissed = True
            self.entity_prompt_choice = bool(should_convert)
            self._set_setting("entity_prompt_dismissed", "1")
            self._set_setting(
                "entity_prompt_choice", "1" if should_convert else "0"
            )
        if not should_convert:
            return text
        return convert_dependent_chars_to_entities(
            text,
            found,
            named_map=active_map,
            prefer_named=prefer_named,
        )

    def _handle_dropped_paths(self, paths: list[str], kind: str):
        if not paths or self.is_running or getattr(self, "_sequential_rules_active", False):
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
            if os.path.isdir(first):
                self.status_msg_var.set(
                    "フォルダはテキスト欄へ読み込めません。ファイルを指定してください"
                )
                return
            if len(paths) > 1:
                self.status_msg_var.set(
                    f"{len(paths)} 件ドロップされましたが、先頭の1件のみ読み込みます"
                )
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

            if kind == "dir":
                folder = os.path.dirname(first_file)
                if folder and os.path.isdir(folder):
                    norm_dir = os.path.normpath(folder)
                    if not ModernDialog.ask_yes_no(
                        self.root,
                        "対象フォルダの変更確認",
                        f"ドロップされたファイルの親フォルダを検索対象に設定しますか？\n\n{norm_dir}",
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

            if kind == "before_text" and len(file_candidates) == 1:
                load_as_query = ModernDialog.ask_yes_no(
                    self.root,
                    "検索テキストの読込確認",
                    f"ドロップされたファイル「{os.path.basename(first_file)}」の中身を\n"
                    f"「検索するテキスト」に読み込みますか？\n\n"
                    f"対象ファイル:\n{first_file}",
                    confirm_text="読み込む",
                    cancel_text="キャンセル",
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

            added = 0
            enc_opt = self.encoding_var.get()
            search_raw = self.before_text.get("1.0", "end-1c")
            norm_search = search_raw.replace("\r\n", "\n").replace("\r", "\n")
            compiled_pat, _reg_err = self._prepare_search_matcher(search_raw)
            readable: list[tuple[str, str, str]] = []
            for p in file_candidates:
                content, det_enc = self._read_file_with_encoding(p, enc_opt)
                if content is not None and det_enc is not None:
                    readable.append((p, content, det_enc))
            if not readable:
                ModernDialog.show_warning(
                    self.root,
                    "確認",
                    "ドロップされたファイルはどれも読み込めませんでした。\n"
                    "既存の一覧はそのまま残しています。",
                )
                return
            if replace_existing:
                self.clear_file_list()
            for p, content, det_enc in readable:
                if True:
                    norm_content = content.replace("\r\n", "\n").replace("\r", "\n")
                    if compiled_pat is not None:
                        hit_cnt = len(list(compiled_pat.finditer(norm_content)))
                    else:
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
                ignored_note = (
                    f"（フォルダ {len(dir_candidates)} 件は無視しました）"
                    if dir_candidates
                    else ""
                )
                skipped_note = (
                    f"（読めなかったファイル {len(file_candidates) - len(readable)} 件）"
                    if len(readable) < len(file_candidates)
                    else ""
                )
                self.status_msg_var.set(
                    f"D&D で {added} 件のファイルを一覧に反映しました{ignored_note}{skipped_note}"
                )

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
                    "command": lambda v=text_val, w=widget: (
                    self._replace_text_widget_content(w, v)
                    if self._confirm_overwrite_editor([(w, v)], "履歴からの読込")
                    else None
                ),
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

    def _sync_regex_ui_from_state(self):
        for attr, value in (
            ("regex_enabled_var", self.regex_enabled),
            ("regex_multiline_var", self.regex_multiline),
            ("regex_dotall_var", self.regex_dotall),
            ("regex_ignorecase_var", self.regex_ignorecase),
        ):
            var = getattr(self, attr, None)
            if var is not None:
                with contextlib.suppress(tk.TclError):
                    var.set(bool(value))
        mode_var = getattr(self, "regex_mode_var", None)
        if mode_var is not None:
            with contextlib.suppress(tk.TclError):
                mode_var.set(self.regex_mode)
        sync = getattr(self, "_sync_regex_controls_main", None)
        if callable(sync):
            sync()

    def _confirm_overwrite_editor(self, pairs: list[tuple[tk.Text, str]], action: str) -> bool:
        """現在の入力が上書きで消える場合だけ確認する"""
        changed = [
            w for w, new_val in pairs
            if w.get("1.0", "end-1c") and w.get("1.0", "end-1c") != new_val
        ]
        if not changed:
            return True
        return ModernDialog.ask_yes_no(
            self.root,
            "入力内容の上書き確認",
            f"{action}により、現在の入力内容が上書きされます。\n続けますか？",
            confirm_text="上書きする",
            cancel_text="キャンセル",
            kind="warning",
        )

    def _apply_preset_record(self, preset: dict):
        if getattr(self, "_sequential_rules_active", False):
            ModernDialog.show_warning(self.root, "確認", "連続置換の実行中はこの操作はできません。")
            return
        if not self._confirm_overwrite_editor(
            [
                (self.before_text, preset.get("before_text", "")),
                (self.after_text, preset.get("after_text", "")),
            ],
            f"プリセット「{preset.get('name', '')}」の反映",
        ):
            return
        self._replace_text_widget_content(self.before_text, preset.get("before_text", ""))
        self._replace_text_widget_content(self.after_text, preset.get("after_text", ""))
        regex_opts = preset.get("regex_options")
        if isinstance(regex_opts, dict):
            self.regex_enabled = bool(regex_opts.get("enabled", self.regex_enabled))
            self.regex_mode = regex_key_to_label(
                str(regex_opts.get("mode", regex_mode_to_key(self.regex_mode)))
            )
            self.regex_multiline = bool(
                regex_opts.get("multiline", self.regex_multiline)
            )
            self.regex_dotall = bool(regex_opts.get("dotall", self.regex_dotall))
            self.regex_ignorecase = bool(
                regex_opts.get("ignorecase", self.regex_ignorecase)
            )
            self._sync_regex_ui_from_state()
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

    # プログラム的な一括置換（プリセット読込・連続置換など）の入口。
    # 入力監視を抑制しスナップショットを更新することで、読み込んだ
    # 内容に対して変換確認を出さない。直接 delete/insert する経路を
    # 増やすと確認ダイアログの誤発火や見逃しにつながるため、必ずここを通す。
    def _replace_text_widget_content(self, widget: tk.Text, value: str):
        value = _normalize_surrogate_pairs(value)
        self._editor_input_suppress += 1
        # 無効化中（連続置換の編集ロック等）はプログラムからの書き換えも
        # 無視されるため、一時的に有効化してから元の状態へ戻す
        prev_state = str(widget.cget("state"))
        try:
            if prev_state != tk.NORMAL:
                widget.config(state=tk.NORMAL)
            widget.delete("1.0", tk.END)
            widget.insert("1.0", value)
        finally:
            if prev_state != tk.NORMAL:
                with contextlib.suppress(tk.TclError):
                    widget.config(state=prev_state)
            self._editor_input_suppress -= 1
        if widget is getattr(self, "before_text", None):
            self._editor_prev_content["before"] = value
        elif widget is getattr(self, "after_text", None):
            self._editor_prev_content["after"] = value
        self._schedule_save_texts()
        self._refresh_undo_redo_buttons()
        self._apply_text_decorations_all()

    def _show_text_context_menu(self, event):
        widget = event.widget
        self._last_editable_widget = widget

        is_text_widget = isinstance(widget, tk.Text)
        is_entry_widget = isinstance(widget, tk.Entry)

        text_sel_ranges: list[tuple[str, str]] = []
        entry_sel_indices: tuple[int, int] | None = None

        with contextlib.suppress(tk.TclError):
            if is_text_widget:
                ranges = widget.tag_ranges(tk.SEL)
                for i in range(0, len(ranges) - 1, 2):
                    text_sel_ranges.append((str(ranges[i]), str(ranges[i + 1])))
            elif is_entry_widget and widget.selection_present():
                first_idx = widget.index(tk.SEL_FIRST)
                last_idx = widget.index(tk.SEL_LAST)
                entry_sel_indices = (int(first_idx), int(last_idx))

        has_selection = bool(text_sel_ranges) or (entry_sel_indices is not None)

        has_clipboard = False
        with contextlib.suppress(tk.TclError):
            clip = self.root.clipboard_get()
            has_clipboard = bool(clip)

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

        def _restore_selection():
            with contextlib.suppress(tk.TclError):
                if not widget.winfo_exists():
                    return
                if is_text_widget:
                    widget.tag_configure(
                        tk.SEL,
                        background="#bfdbfe",
                        foreground=self.TEXT_MAIN,
                    )
                    if text_sel_ranges:
                        widget.tag_remove(tk.SEL, "1.0", tk.END)
                        for s_idx, e_idx in text_sel_ranges:
                            widget.tag_add(tk.SEL, s_idx, e_idx)
                        widget.tag_raise(tk.SEL)
                elif is_entry_widget and entry_sel_indices is not None:
                    f_i, l_i = entry_sel_indices
                    widget.selection_range(f_i, l_i)

        def _on_menu_close():
            def _after_close():
                with contextlib.suppress(tk.TclError):
                    if widget.winfo_exists():
                        widget.focus_set()
                _restore_selection()

            self._safe_ui_after(15, _after_close)

        popup = ModernPopupMenu(
            self.root,
            items=menu_items,
            on_close=_on_menu_close,
            min_width=215,
            bg_outer=self.BG_APP,
        )
        serial = getattr(event, "serial", None)
        popup.show_at(event.x_root, event.y_root, event_serial=serial)
        _restore_selection()
        return "break"

    def _get_active_editable_widget(self):
        w = self.root.focus_get()
        if isinstance(w, (tk.Text, tk.Entry)) or w == self.tree:
            return w
        return self._last_editable_widget

    def edit_undo(self):
        w = self._get_active_editable_widget()
        if isinstance(w, tk.Text):
            self._editor_input_suppress += 1
            try:
                with contextlib.suppress(tk.TclError):
                    w.edit_undo()
            finally:
                self._editor_input_suppress -= 1
            self._reset_editor_input_snapshots()
        self._refresh_undo_redo_buttons()
        self._apply_text_decorations_all()

    def edit_redo(self):
        w = self._get_active_editable_widget()
        if isinstance(w, tk.Text):
            self._editor_input_suppress += 1
            try:
                with contextlib.suppress(tk.TclError):
                    w.edit_redo()
            finally:
                self._editor_input_suppress -= 1
            self._reset_editor_input_snapshots()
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
            if isinstance(w, tk.Text):
                self._capture_paste_context(w)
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
        """引用符を尊重して引数を分割する（--opt="a b" や --file="{filepath}" 対応）"""
        cleaned = (raw_args or "").strip()
        if not cleaned:
            return [], None
        tokens: list[str] = []
        buf: list[str] = []
        quote: str | None = None
        for ch in cleaned:
            if quote:
                if ch == quote:
                    quote = None
                else:
                    buf.append(ch)
            elif ch in ('"', "'"):
                quote = ch
            elif ch.isspace():
                if buf:
                    tokens.append("".join(buf))
                    buf = []
            else:
                buf.append(ch)
        if buf:
            tokens.append("".join(buf))
        if quote:
            return tokens, "引用符が閉じていません"
        return tokens, None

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
                    resolved = shutil.which(exe) if os.sep not in exe else None
                    if resolved:
                        exe = resolved
                    else:
                        ModernDialog.show_error(
                            self.root,
                            "エラー",
                            f"指定された外部エディタが見つかりません:\n{exe}",
                        )
                        return
                cmd, parse_err = self._build_editor_command(
                    exe, self.exec_extra_args, filepath
                )
                # 設定ファイル由来の実行設定は、セッション初回に明示確認する
                exec_key = (os.path.normcase(os.path.abspath(exe)), self.exec_extra_args)
                if getattr(self, "_exec_confirmed_key", None) != exec_key:
                    if not ModernDialog.ask_yes_no(
                        self.root,
                        "外部プログラム実行の確認",
                        "以下の外部プログラムでファイルを開きますか？\n\n"
                        f"プログラム: {exe}\n"
                        f"引数: {self.exec_extra_args or '(なし)'}\n"
                        f"対象: {filepath}",
                        confirm_text="実行する",
                        cancel_text="キャンセル",
                        kind="warning",
                    ):
                        return
                    self._exec_confirmed_key = exec_key
                if parse_err:
                    if not ModernDialog.ask_yes_no(
                        self.root,
                        "引数解釈の注意",
                        f"起動オプション引数の引用符解釈に警告があります（{parse_err}）。\n"
                        "分割された引数で起動しますか？",
                        confirm_text="起動する",
                        cancel_text="キャンセル",
                        kind="warning",
                    ):
                        return
                subprocess.Popen(cmd, shell=False)
            else:
                # 実行可能ファイルのダブルクリックで起動してしまわないようにする
                if os.path.splitext(filepath)[1].lower() in _EXECUTABLE_EXTENSIONS:
                    ModernDialog.show_warning(
                        self.root,
                        "確認",
                        "実行可能ファイルのため、関連付けでは開きません。\n"
                        "設定で外部エディタを指定してください。\n\n"
                        f"{filepath}",
                    )
                    return
                if hasattr(os, "startfile"):
                    os.startfile(filepath)
                elif sys.platform == "darwin":
                    subprocess.Popen(["open", filepath])
                else:
                    subprocess.Popen(["xdg-open", filepath])
        except Exception as exc:
            ModernDialog.show_error(self.root, "起動エラー", f"ファイルを開けませんでした:\n{exc}")

    def _toggle_check(self, item_id: str, force_state: bool | None = None):
        if getattr(self, "_sequential_rules_active", False) and not getattr(
            self, "_sequential_rechecking", False
        ):
            return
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
        if getattr(self, "_sequential_rules_active", False):
            ModernDialog.show_warning(self.root, "確認", "連続置換の実行中は一覧を変更できません。")
            return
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
            kind="warning",
        ):
            return
        for item_id in checked_ids:
            if self.last_anchor_item == item_id:
                self.last_anchor_item = None
            removed = self.item_data.pop(item_id, None)
            if removed:
                self._item_path_index.pop(
                    os.path.normcase(os.path.abspath(removed.get("full_path", ""))),
                    None,
                )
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
        if getattr(self, "_sequential_rules_active", False):
            ModernDialog.show_warning(self.root, "確認", "連続置換の実行中は一覧を変更できません。")
            return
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
            kind="warning",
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
        if getattr(self, "_sequential_rules_active", False):
            ModernDialog.show_warning(self.root, "確認", "連続置換の実行中は開けません。")
            return
        dlg = tk.Toplevel(self.root)
        dlg.title("置換プリセット管理")
        dlg.geometry("520x380")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        apply_titlebar_color(dlg, self.BG_CARD)

        prev_grab = None
        with contextlib.suppress(tk.TclError):
            prev_grab = self.root.grab_current()

        font_norm = ("Meiryo UI", 9)
        name_var = tk.StringVar()

        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=14)
        frame.pack(fill=tk.BOTH, expand=True)

        tk.Label(
            frame,
            text="プリセット名（検索・置換テキスト／日付保持／正規表現設定を保存。対象フォルダ・フィルタ等は保存されません）",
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
            if any(p.get("name") == pname for p in preset_cache):
                if not ModernDialog.ask_yes_no(
                    dlg,
                    "プリセット上書き確認",
                    f"プリセット「{pname}」は既に存在します。\n上書きしますか？",
                    confirm_text="上書きする",
                    cancel_text="キャンセル",
                    kind="warning",
                ):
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
                regex_options={
                    "enabled": bool(self.regex_enabled),
                    "mode": regex_mode_to_key(self.regex_mode),
                    "multiline": bool(self.regex_multiline),
                    "dotall": bool(self.regex_dotall),
                    "ignorecase": bool(self.regex_ignorecase),
                },
            )
            refresh_list()
            self.status_msg_var.set(f"プリセット「{pname}」を保存しました")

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
                kind="warning",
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

        def _on_dlg_destroy(ev=None):
            if ev is not None and ev.widget is not dlg:
                return
            if prev_grab is not None:
                with contextlib.suppress(tk.TclError):
                    if prev_grab.winfo_exists():
                        prev_grab.grab_set()
                        prev_grab.lift()
                        prev_grab.focus_set()

        dlg.bind("<Destroy>", _on_dlg_destroy, add="+")
        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()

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
        # \u2603 のようなエスケープ展開後の文字も検査する（後方参照は除く）
        text = _BACKREF_TOKEN_PATTERN.sub("", _unescape_replacement_text(text))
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

    def open_replace_preview_dialog(
        self,
        proceed_to_replace: bool = False,
        allow_replace_action: bool = True,
        parent_win: tk.Misc | None = None,
    ):
        if self.is_running:
            return
        targets = [
            (item_id, info)
            for item_id, info in self.item_data.items()
            if info["checked"] and os.path.isfile(info["full_path"])
        ]
        if not targets:
            ModernDialog.show_warning(
                parent_win or self.root, "確認", "プレビュー対象のファイルがチェックされていません。"
            )
            return

        search_str = self.before_text.get("1.0", "end-1c")
        replace_str = self.after_text.get("1.0", "end-1c")
        if not search_str:
            ModernDialog.show_warning(
                parent_win or self.root, "確認", "「検索するテキスト」を入力してください。"
            )
            return

        compiled_pat, reg_err = self._prepare_search_matcher(search_str)
        if reg_err:
            ModernDialog.show_error(parent_win or self.root, "正規表現エラー", reg_err)
            return

        cfg = {
            "regex_enabled": bool(self.regex_enabled),
            "regex_mode": self.regex_mode,
            "regex_multiline": bool(self.regex_multiline),
            "regex_dotall": bool(self.regex_dotall),
            "regex_ignorecase": bool(self.regex_ignorecase),
            "enc_option": self.encoding_var.get(),
            "nl_choice": self.newline_var.get(),
        }
        cancel_ev = threading.Event()
        wait_dlg, wait_label, close_wait = self._show_wait_dialog(
            "置換前プレビューを作成中",
            f"{len(targets)} 件のファイルを確認しています...",
            on_cancel=cancel_ev.set,
        )

        def _progress(done: int, total: int):
            self._safe_ui_after(
                0, wait_label.set, f"プレビュー作成中...（{done} / {total} ファイル）"
            )

        def _worker():
            try:
                payload = self._compute_replace_preview(
                    targets, search_str, replace_str, compiled_pat, cfg,
                    cancel_ev, _progress,
                )
            except Exception as exc:
                payload = {"error": f"{type(exc).__name__}: {exc}"}
            self._safe_ui_after(0, _finish, payload)

        def _finish(payload):
            close_wait()
            if payload.get("cancelled"):
                self.status_msg_var.set("プレビュー作成をキャンセルしました")
                return
            if payload.get("error"):
                ModernDialog.show_error(
                    parent_win or self.root, "正規表現置換エラー", payload["error"]
                )
                return
            self._display_replace_preview(
                payload, targets, search_str, replace_str,
                proceed_to_replace, allow_replace_action, parent_win,
            )

        _t = threading.Thread(target=_worker, daemon=True)
        self._register_aux_worker(_t)
        _t.start()

    # プレビュー生成はワーカー側で完結させ、結果データだけを UI へ渡す。
    # 表示上限（先頭1000ファイル・各20箇所）は描画負荷対策であり、
    # 置換自体の対象を絞るものではない。行番号は改行位置リスト＋
    # 二分探索で求める（一致ごとに全文 count すると二乗で重くなる）。
    def _compute_replace_preview(
        self, targets, search_str, replace_str, compiled_pat, cfg, cancel_ev, progress_cb
    ) -> dict:
        enc_option = cfg["enc_option"]
        nl_choice = cfg["nl_choice"]
        norm_search = search_str.replace("\r\n", "\n").replace("\r", "\n")
        norm_replace = replace_str.replace("\r\n", "\n").replace("\r", "\n")

        file_diffs: list[dict] = []
        preview_files = 0
        preview_hits = 0
        mixed_newline_files = 0
        bom_added_files = 0
        truncated_files = 0
        truncated_hits = 0
        MAX_PREVIEW_FILES = 1000
        MAX_PREVIEW_HITS_PER_FILE = 20

        import bisect as _bisect

        def _make_line_index(text: str):
            positions = [m.start() for m in re.finditer("\n", text)]
            return lambda pos: _bisect.bisect_left(positions, max(0, pos))

        for target_idx, (_, info) in enumerate(targets):
            if cancel_ev.is_set():
                return {"cancelled": True}
            if target_idx % 10 == 0 and progress_cb is not None:
                progress_cb(target_idx, len(targets))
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
                regex_enabled=cfg["regex_enabled"],
                regex_mode=cfg["regex_mode"],
                regex_multiline=cfg["regex_multiline"],
                regex_dotall=cfg["regex_dotall"],
                regex_ignorecase=cfg["regex_ignorecase"],
                compiled_pattern=compiled_pat,
            )
            if rep_err:
                return {"error": rep_err}
            if cnt <= 0:
                continue

            final_content = self._apply_target_newline(replaced_norm, original_nl, nl_choice)
            if final_content == content:
                continue

            preview_files += 1
            preview_hits += cnt
            nl_kinds = {
                kind
                for kind, cnt_nl in (
                    ("\r\n", content.count("\r\n")),
                    ("\n", content.count("\n") - content.count("\r\n")),
                    ("\r", content.count("\r") - content.count("\r\n")),
                )
                if cnt_nl > 0
            }
            if len(nl_kinds) > 1:
                mixed_newline_files += 1
            if enc_option == "UTF-8 (BOM付)" and not content.startswith("\ufeff"):
                bom_added_files += 1

            orig_lines = norm_content.splitlines(keepends=False)
            new_lines = replaced_norm.splitlines(keepends=False)
            _orig_line_at = _make_line_index(norm_content)
            _new_line_at = _make_line_index(replaced_norm)
            hit_entries: list[dict] = []

            mode_key = regex_mode_to_key(cfg["regex_mode"])
            use_search_regex = bool(
                cfg["regex_enabled"] and mode_key in (REGEX_MODE_SEARCH_ONLY, REGEX_MODE_BOTH)
            )
            use_replace_regex = bool(
                cfg["regex_enabled"] and mode_key in (REGEX_MODE_REPLACE_ONLY, REGEX_MODE_BOTH)
            )

            if use_search_regex and compiled_pat is not None:
                expanded_repl = (
_build_regex_sub_template(norm_replace)
                    if use_replace_regex
                    else norm_replace.replace("\\", "\\\\")
                )
                cum_delta = 0
                for hit_idx, m in enumerate(compiled_pat.finditer(norm_content)):
                    if hit_idx >= MAX_PREVIEW_HITS_PER_FILE:
                        truncated_hits += cnt - MAX_PREVIEW_HITS_PER_FILE
                        break
                    pos, end_pos = m.start(), m.end()
                    orig_start_line = _orig_line_at(pos)
                    orig_end_line = _orig_line_at(end_pos)
                    try:
                        sub_val = m.expand(expanded_repl)
                    except re.error:
                        sub_val = norm_replace
                    new_pos = pos + cum_delta
                    new_end_pos = new_pos + len(sub_val)
                    new_start_line = _new_line_at(new_pos)
                    new_end_line = _new_line_at(new_end_pos)
                    cum_delta += len(sub_val) - (end_pos - pos)

                    sub_lines = sub_val.splitlines(keepends=False) if sub_val else [""]
                    hit_lines: list[tuple[str, str | None]] = []
                    for l_i in range(orig_start_line, min(orig_end_line + 1, len(orig_lines))):
                        hit_lines.append((f"  L{l_i + 1:>4} - : {orig_lines[l_i]}\n", "prev_del"))
                    for s_i in range(new_start_line, min(new_end_line + 1, len(new_lines))):
                        hit_lines.append((f"  L{s_i + 1:>4} + : {new_lines[s_i]}\n", "prev_add"))
                    if not any(tag == "prev_add" for _, tag in hit_lines):
                        for s_i, s_line in enumerate(sub_lines):
                            hit_lines.append((f"  L{new_start_line + 1 + s_i:>4} + : {s_line}\n", "prev_add"))

                    if hit_lines:
                        hit_entries.append(
                            {
                                "label": f"  [一致 #{hit_idx + 1} (L{orig_start_line + 1})]\n",
                                "lines": hit_lines,
                            }
                        )
            else:
                repl_piece = (
                    _unescape_replacement_text(norm_replace)
                    if use_replace_regex
                    else norm_replace
                )
                start_pos = 0
                hit_idx = 0
                cum_delta = 0
                while True:
                    pos = norm_content.find(norm_search, start_pos)
                    if pos == -1:
                        break
                    end_pos = pos + len(norm_search)

                    orig_start_line = _orig_line_at(pos)
                    orig_end_line = _orig_line_at(end_pos)

                    new_pos = pos + cum_delta
                    new_end_pos = new_pos + len(repl_piece)
                    new_start_line = _new_line_at(new_pos)
                    new_end_line = _new_line_at(new_end_pos)
                    cum_delta += len(repl_piece) - len(norm_search)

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
                    if hit_idx >= MAX_PREVIEW_HITS_PER_FILE:
                        truncated_hits += max(0, cnt - MAX_PREVIEW_HITS_PER_FILE)
                        break

            if not hit_entries:
                if len(orig_lines) + len(new_lines) > 5000:
                    hit_entries.append(
                        {"label": "  [差分省略: 行数が多いため]\n", "lines": []}
                    )
                    file_diffs.append(
                        {
                            "header": f"■ {os.path.basename(full_path)}  ({cnt} 箇所)  [{full_path}]\n",
                            "hits": hit_entries,
                        }
                    )
                    continue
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

            if len(file_diffs) < MAX_PREVIEW_FILES:
                file_diffs.append(
                    {
                        "header": f"■ {os.path.basename(full_path)}  ({cnt} 箇所)  [{full_path}]\n",
                        "hits": hit_entries,
                    }
                )
            else:
                truncated_files += 1

        return {
            "file_diffs": file_diffs,
            "preview_files": preview_files,
            "preview_hits": preview_hits,
            "mixed_newline_files": mixed_newline_files,
            "bom_added_files": bom_added_files,
            "truncated_files": truncated_files,
            "truncated_hits": truncated_hits,
            "nl_choice": nl_choice,
        }

    def _display_replace_preview(
        self, payload, targets, search_str, replace_str,
        proceed_to_replace, allow_replace_action, parent_win,
    ):
        file_diffs = payload["file_diffs"]
        preview_files = payload["preview_files"]
        preview_hits = payload["preview_hits"]
        mixed_newline_files = payload["mixed_newline_files"]
        bom_added_files = payload["bom_added_files"]
        truncated_files = payload["truncated_files"]
        truncated_hits = payload["truncated_hits"]
        nl_choice = payload["nl_choice"]
        host_win = parent_win.winfo_toplevel() if parent_win is not None else self.root
        prev_grab = None
        with contextlib.suppress(tk.TclError):
            prev_grab = host_win.grab_current()

        dlg = tk.Toplevel(host_win)
        dlg.title("置換前プレビュー")
        dlg.geometry("780x540")
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(host_win)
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
        whole_file_notes = []
        if nl_choice != "変更しない":
            whole_file_notes.append(f"全ファイルの改行コードを{nl_choice}へ統一します")
        if mixed_newline_files:
            whole_file_notes.append(
                f"改行が混在するファイルが{mixed_newline_files}件あり、少数派の改行も多数派へ統一されます"
            )
        if bom_added_files:
            whole_file_notes.append(
                f"BOMなしファイル{bom_added_files}件にBOMが付加されます"
            )
        if truncated_files or truncated_hits:
            whole_file_notes.append(
                f"表示は先頭{len(file_diffs)}ファイル・各ファイル先頭20箇所まで"
                f"（省略: {truncated_files}ファイル / {truncated_hits}箇所）"
            )
        if whole_file_notes:
            summary_text += "\n※ " + " / ".join(whole_file_notes)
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

        render_state = {"token": 0}

        def render_preview_body(*_):
            render_state["token"] += 1
            token = render_state["token"]
            segments: list[tuple[str, str | None]] = []
            if not file_diffs:
                segments.append(("置換対象の変更箇所はありません。", None))
            else:
                show_all = show_all_var.get()
                partial_line_limit = 5
                for f_item in file_diffs:
                    segments.append((f_item["header"], "prev_header"))
                    for h_entry in f_item["hits"]:
                        segments.append((h_entry["label"], "prev_hit_lbl"))
                        lines = h_entry["lines"]
                        shown_lines = lines if show_all else lines[:partial_line_limit]
                        segments.extend(shown_lines)
                        if not show_all and len(lines) > partial_line_limit:
                            rem = len(lines) - partial_line_limit
                            segments.append((
                                f"    ...（この箇所の残り {rem} 行は省略：「全差分を表示」で全件表示）\n",
                                "prev_muted",
                            ))
                    segments.append(("\n", None))

            txt.config(state=tk.NORMAL)
            txt.delete("1.0", tk.END)

            def _insert_chunk(start_idx: int):
                if token != render_state["token"] or not txt.winfo_exists():
                    return
                end_idx = min(len(segments), start_idx + 300)
                for seg_text, seg_tag in segments[start_idx:end_idx]:
                    s_pos = txt.index("end-1c")
                    txt.insert("end-1c", seg_text)
                    if seg_tag:
                        txt.tag_add(seg_tag, s_pos, "end-1c")
                if end_idx < len(segments):
                    # UIを止めないよう少しずつ描画する（1000ファイルでも応答なしにしない）
                    txt.after(1, lambda: _insert_chunk(end_idx))
                    return
                if int(txt.index("end-1c").split(".")[0]) <= 2000:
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

            _insert_chunk(0)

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
            if proceed_to_replace:
                self._execute_replace_worker(targets, search_str, replace_str)
            else:
                # メニュー等から開いたプレビューは事前警告をバイパスしない
                self.start_replace(_from_preview=True)

        if allow_replace_action and (proceed_to_replace or preview_files > 0):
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

        def _on_preview_destroy(ev=None):
            if ev is not None and ev.widget is not dlg:
                return
            if prev_grab is not None:
                with contextlib.suppress(tk.TclError):
                    if prev_grab.winfo_exists():
                        prev_grab.grab_set()
                        prev_grab.lift()
                        prev_grab.focus_set()

        dlg.bind("<Destroy>", _on_preview_destroy, add="+")
        dlg.update_idletasks()
        px = host_win.winfo_rootx() + (host_win.winfo_width() - dlg.winfo_width()) // 2
        py = host_win.winfo_rooty() + (host_win.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()
        if parent_win is not None:
            host_win.wait_window(dlg)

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
        if getattr(self, "_sequential_rules_active", False):
            return
        gens = self.backup_max_gens if max_gens is None else max_gens
        if gens <= 0 or not os.path.isdir(backup_root):
            return
        try:
            names = os.listdir(backup_root)
        except OSError:
            return
        managed_dirs: list[str] = []
        is_junction = getattr(os.path, "isjunction", None)
        for d in names:
            if not self._is_backup_managed_folder_name(d):
                continue
            full_d = os.path.join(backup_root, d)
            # リンク／ジャンクション先を再帰削除しない
            if os.path.islink(full_d) or (callable(is_junction) and is_junction(full_d)):
                continue
            if os.path.isdir(full_d) and _is_path_inside(full_d, backup_root):
                managed_dirs.append(full_d)
        # mtime ではなく世代名のタイムスタンプ順で判定し、直近世代を誤削除しない
        managed_dirs.sort(key=lambda p: os.path.basename(p), reverse=True)
        for old_dir in managed_dirs[gens:]:
            with contextlib.suppress(OSError):
                shutil.rmtree(old_dir)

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

    def _create_backup_file_worker(
        self,
        full_path: str,
        run_folder_name: str,
        base_backup: str,
        base_root: str | None = None,
    ) -> tuple[bool, str | None]:
        """ワーカースレッド安全：UIを呼ばずにバックアップファイルを作成し、(成功, エラー詳細) を返す"""
        rel_path = self._compute_backup_relative_path(full_path, base_root=base_root)
        try:
            if os.path.basename(run_folder_name) != run_folder_name:
                return False, "バックアップフォルダ名が不正です"
            run_root = os.path.join(base_backup, run_folder_name)
            dest_path = os.path.join(run_root, rel_path)
            if not _is_path_inside(dest_path, run_root):
                return False, f"バックアップ先が想定範囲外です: {dest_path}"
            if os.path.lexists(dest_path):
                return False, f"バックアップ先が既に存在します: {dest_path}"
            _copy_file_exclusive(full_path, dest_path)
            return True, None
        except OSError as exc:
            return False, str(exc)

    def _create_backup_if_enabled(
        self,
        full_path: str,
        run_folder_name: str,
        base_root: str | None = None,
        backup_root_override: str | None = None,
    ) -> str | None:
        base_backup = backup_root_override or self._get_backup_root_dir()
        ok, err_msg = self._create_backup_file_worker(
            full_path, run_folder_name, base_backup, base_root=base_root
        )
        if ok:
            return base_backup
        user_bk = get_user_backup_dir()
        same_dir = os.path.normcase(os.path.abspath(base_backup)) == os.path.normcase(
            os.path.abspath(user_bk)
        )
        if not same_dir and is_dir_writable(user_bk):
            ok2, _ = self._create_backup_file_worker(
                full_path, run_folder_name, user_bk, base_root=base_root
            )
            if ok2:
                return user_bk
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
            _fd, tmp_meta = tempfile.mkstemp(dir=dest_root, prefix=".manifest_", suffix=".tmp")
            with os.fdopen(_fd, "w", encoding="utf-8") as jf:
                json.dump(manifest, jf, ensure_ascii=False, indent=2)
                jf.flush()
                os.fsync(jf.fileno())
            os.replace(tmp_meta, json_meta_path)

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

            _fd, tmp_info = tempfile.mkstemp(dir=dest_root, prefix=".info_", suffix=".tmp")
            with os.fdopen(_fd, "w", encoding="utf-8-sig", newline="\r\n") as f:
                f.write("\n".join(lines) + "\n")
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp_info, info_path)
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
                if os.path.getsize(manifest_path) > _MAX_BACKUP_MANIFEST_BYTES:
                    raise ValueError("manifest too large")
                with open(manifest_path, "r", encoding="utf-8") as jf:
                    m_data = json.load(jf)
                if isinstance(m_data, dict):
                    parsed["created_at"] = str(m_data.get("created_at", ""))
                    parsed["memo"] = str(m_data.get("memo", ""))
                    parsed["search_root"] = str(m_data.get("search_root", ""))
                    raw_entries = m_data.get("entries", [])
                    if isinstance(raw_entries, list):
                        parsed["count_text"] = f"{len(raw_entries)} 件"
                        for ent in raw_entries[:100000]:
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
            if os.path.getsize(info_path) > _MAX_BACKUP_MANIFEST_BYTES:
                return parsed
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
            # 改ざんマニフェストによるバックアップフォルダ外の読み出しを防ぐ
            if os.path.isabs(rel_p):
                continue
            src_file = os.path.join(bk_dir, os.path.normpath(rel_p))
            dest_path = os.path.normpath(orig_p)
            if not os.path.isabs(dest_path):
                continue
            if os.path.isfile(src_file) and _is_path_inside(src_file, bk_dir):
                pairs.append((src_file, dest_path))
                seen_src.add(os.path.normcase(os.path.abspath(src_file)))

        search_root = info["search_root"] or self.dir_var.get().strip()
        guessed_count = 0
        guessed_srcs: set[str] = set()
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
                if not _is_path_inside(src_file, bk_dir):
                    continue
                rel = os.path.relpath(src_file, bk_dir)
                if search_root:
                    dest_guess = os.path.join(os.path.normpath(search_root), rel)
                    pairs.append((src_file, os.path.normpath(dest_guess)))
                    guessed_count += 1
                    guessed_srcs.add(norm_src)
        self._last_restore_guessed_count = guessed_count
        self._last_restore_guessed_srcs = guessed_srcs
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
        backup_roots = [base_backup]
        _user_bk = get_user_backup_dir()
        if os.path.normcase(os.path.abspath(_user_bk)) != os.path.normcase(
            os.path.abspath(base_backup)
        ):
            backup_roots.append(_user_bk)
        if not any(os.path.isdir(r) for r in backup_roots):
            ModernDialog.show_info(
                self.root, "バックアップなし", f"バックアップフォルダが見つかりません:\n{base_backup}"
            )
            return

        generations: list[str] = []
        try:
            for _root in backup_roots:
                if not os.path.isdir(_root):
                    continue
                for d in os.listdir(_root):
                    if self._is_backup_managed_folder_name(d):
                        full_d = os.path.join(_root, d)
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
        apply_titlebar_color(dlg, self.BG_CARD)

        prev_grab = None
        with contextlib.suppress(tk.TclError):
            prev_grab = self.root.grab_current()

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
            text="復元するファイルを選択（複数選択可）",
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
            _guessed = getattr(self, "_last_restore_guessed_srcs", set())
            for _i, (_src, dest_p) in enumerate(current_pairs):
                _is_g = os.path.normcase(os.path.abspath(_src)) in _guessed
                file_lb.insert(tk.END, ("（推測）" if _is_g else "") + dest_p)
                if not _is_g:
                    file_lb.selection_set(_i)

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
            if not picked_indices:
                ModernDialog.show_warning(
                    dlg, "確認", "復元するファイルを選択してください。"
                )
                return
            pairs = [current_pairs[i] for i in picked_indices if 0 <= i < len(current_pairs)]

            if not pairs:
                ModernDialog.show_warning(
                    dlg, "確認", "このバックアップ世代から復元できるファイルが見つかりません。"
                )
                return

            if not ModernDialog.ask_yes_no(
                dlg,
                "復元の実行確認",
                f"バックアップ世代「{os.path.basename(g_path)}」から\n"
                f"{len(pairs)} 件のファイルを元の場所へ上書き復元しますか？"
                + (
                    f"\n\n※ うち {self._last_restore_guessed_count} 件はメタデータが無いため、"
                    "復元先を現在の対象フォルダから推測しています。"
                    "一覧の復元先パスを確認してください。"
                    if getattr(self, "_last_restore_guessed_count", 0)
                    else ""
                ),
                confirm_text="復元実行",
                cancel_text="キャンセル",
                variant="primary",
                kind="warning",
            ):
                return

            cancel_ev = threading.Event()
            _wait, wait_label, close_wait = self._show_wait_dialog(
                "バックアップから復元中",
                f"{len(pairs)} 件のファイルを復元しています...",
                on_cancel=cancel_ev.set,
            )

            def _restore_worker():
                restored_cnt = 0
                restored_paths: list[str] = []
                failed_list: list[str] = []
                for idx, (src_file, dest_file) in enumerate(pairs):
                    if cancel_ev.is_set():
                        break
                    if idx % 10 == 0:
                        self._safe_ui_after(
                            0, wait_label.set,
                            f"復元中...（{idx} / {len(pairs)} 件）",
                        )
                    try:
                        if os.path.islink(dest_file):
                            failed_list.append(
                                f"{dest_file}: シンボリックリンクのためスキップ"
                            )
                            continue
                        _copy_file_atomic(src_file, dest_file)
                        restored_cnt += 1
                        restored_paths.append(dest_file)
                    except OSError as exc:
                        failed_list.append(f"{dest_file}: {exc}")
                self._safe_ui_after(
                    0, _restore_done, restored_cnt, restored_paths, failed_list,
                    cancel_ev.is_set(),
                )

            def _restore_done(restored_cnt, restored_paths, failed_list, cancelled):
                close_wait()
                self._sync_restored_targets_in_list(restored_paths)
                dlg.destroy()
                if cancelled:
                    self.status_msg_var.set(
                        f"復元をキャンセルしました（完了 {restored_cnt} 件）"
                    )
                elif failed_list:
                    ModernDialog.show_warning(
                        self.root,
                        "復元完了（一部エラー）",
                        f"復元完了: {restored_cnt} 件 / 失敗: {len(failed_list)} 件\n\n"
                        + "\n".join(failed_list[:8]),
                    )
                else:
                    self.status_msg_var.set(
                        f"バックアップから {restored_cnt} 件を復元しました"
                    )

            _t = threading.Thread(target=_restore_worker, daemon=True)
            self._register_aux_worker(_t)
            _t.start()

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

        def _on_dlg_destroy(ev=None):
            if ev is not None and ev.widget is not dlg:
                return
            if prev_grab is not None:
                with contextlib.suppress(tk.TclError):
                    if prev_grab.winfo_exists():
                        prev_grab.grab_set()
                        prev_grab.lift()
                        prev_grab.focus_set()

        dlg.bind("<Destroy>", _on_dlg_destroy, add="+")
        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()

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
        if getattr(self, "_sequential_rules_active", False):
            ModernDialog.show_warning(self.root, "確認", "連続置換の実行中は新規作業に切り替えられません。")
            return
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
                kind="warning",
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
                    writer.writerow([_csv_safe_cell(c) for c in ["出力日時", now_str]])
                    writer.writerow([_csv_safe_cell(c) for c in ["対象フォルダ", self.dir_var.get()]])
                    writer.writerow([_csv_safe_cell(c) for c in ["ファイル名フィルタ", self.filter_var.get()]])
                    writer.writerow([_csv_safe_cell(c) for c in ["除外パターン", self.exclude_var.get()]])
                    writer.writerow([_csv_safe_cell(c) for c in ["日付保持設定", self._get_date_mode_summary()]])
                    writer.writerow([_csv_safe_cell(c) for c in ["検索するテキスト", search_str]])
                    writer.writerow([_csv_safe_cell(c) for c in ["置き換えるテキスト", replace_str]])
                    writer.writerow([])
                    writer.writerow(
                        ["対象", "状態", "ファイル名", "パス", "個数", "文字コード", "改行コード"]
                    )
                    for item_id in self.tree.get_children():
                        checked_mark = "対象" if self.item_data[item_id]["checked"] else "除外"
                        vals = self.tree.item(item_id, "values")
                        writer.writerow([_csv_safe_cell(c) for c in [checked_mark, *vals]])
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

    # 設定画面は完全タブ方式: セクション見出し（anchor_*）を境界に
    # pack_slaves() の表示順でグループ化し、選択タブのグループだけを
    # 元の pack 情報で再配置する。項目を追加・移動するときは、見出しの
    # 位置関係で所属タブが決まる点に注意（並べ替えで別タブへ移りうる）。
    # 従属項目（変換確認・日付保持の下位3項目など）は親が無効なとき
    # グレーアウトし、保存値自体は勝手に書き換えない。
    def open_exec_option_dialog(self):
        if getattr(self, "_sequential_rules_active", False):
            ModernDialog.show_warning(self.root, "確認", "連続置換の実行中は開けません。")
            return
        dlg = tk.Toplevel(self.root)
        dlg.title("設定 - MultiTextReplacer")
        dlg.geometry("640x840")
        dlg.resizable(True, True)
        dlg.minsize(560, 640)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        apply_titlebar_color(dlg, self.BG_CARD)

        prev_grab = None
        with contextlib.suppress(tk.TclError):
            prev_grab = self.root.grab_current()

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
        dlg_mtime_var = tk.BooleanVar(value=self.preserve_mtime_var.get())
        dlg_ctime_var = tk.BooleanVar(value=self.preserve_ctime_var.get())
        dlg_atime_var = tk.BooleanVar(value=self.preserve_atime_var.get())

        dlg_sub_var = tk.BooleanVar(value=self.sub_var.get())
        dlg_encoding_var = tk.StringVar(value=self.encoding_var.get())
        dlg_newline_var = tk.StringVar(value=self.newline_var.get())
        dlg_filter_var = tk.StringVar(value=self.filter_var.get())
        dlg_exclude_var = tk.StringVar(value=self.exclude_var.get())
        dlg_beginner_var = tk.BooleanVar(value=self.beginner_mode)
        dlg_beginner_simple_var = tk.BooleanVar(value=self.beginner_simple_mode)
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
        dlg_entity_prompt_var = tk.BooleanVar(
            value=not self.entity_prompt_dismissed
        )
        dlg_entity_choice_var = tk.BooleanVar(value=self.entity_prompt_choice)
        dlg_font_size_var = tk.StringVar(value=str(self.editor_font_size))

        dlg_backup_var = tk.BooleanVar(value=self.backup_enabled)
        dlg_backup_dir_var = tk.StringVar(value=self.backup_dir_path)
        dlg_backup_prompt_dismissed_var = tk.BooleanVar(
            value=self.backup_dir_prompt_dismissed
        )
        dlg_backup_gens_var = tk.StringVar(value=str(self.backup_max_gens))

        enabled_var = tk.BooleanVar(value=self.exec_option_enabled)
        exe_var = tk.StringVar(value=self.exec_program_path)
        args_var = tk.StringVar(value=self.exec_extra_args)
        preview_var = tk.StringVar()

        bottom_bar = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=10)
        bottom_bar.pack(side=tk.BOTTOM, fill=tk.X)
        tk.Frame(dlg, height=1, bg=self.BORDER_SOFT).pack(side=tk.BOTTOM, fill=tk.X)

        nav_row = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=8)
        nav_row.pack(fill=tk.X)
        tk.Label(
            nav_row, text="設定カテゴリ:", bg=self.BG_CARD, fg=self.TEXT_SUB,
            font=font_note,
        ).pack(side=tk.LEFT, padx=(0, 8))
        nav_buttons: dict[str, RoundedButton] = {}
        settings_tab_state: dict[str, object] = {}

        def _jump_to_section(key: str):
            show = settings_tab_state.get("show")
            if callable(show):
                show(key)
            for k, btn in nav_buttons.items():
                btn.set_variant("primary" if k == key else "subtle")

        for key, label in [
            ("display", "表示"),
            ("regex", "検索・置換"),
            ("storage", "保存・履歴"),
            ("backup", "バックアップ・連携"),
        ]:
            btn = RoundedButton(
                nav_row, text=label,
                command=lambda k=key: _jump_to_section(k),
                bg_outer=self.BG_CARD, variant="subtle",
                width=122, height=30, radius=8, font=("Meiryo UI", 9),
            )
            btn.pack(side=tk.LEFT, padx=(0, 6))
            nav_buttons[key] = btn
        tk.Frame(dlg, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X)

        scroll_canvas = tk.Canvas(dlg, bg=self.BG_CARD, highlightthickness=0, bd=0)
        v_scroll = ModernScrollbar(
            dlg,
            orient=tk.VERTICAL,
            command=scroll_canvas.yview,
            bg_track=self.BG_CARD,
            thickness=10,
            always_show=True,
        )
        scroll_canvas.configure(yscrollcommand=v_scroll.set)
        scroll_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        _scroll_needed = {"value": False}

        def _update_settings_scrollbar():
            if not (dlg.winfo_exists() and scroll_canvas.winfo_exists()):
                return
            frame.update_idletasks()
            needed = frame.winfo_reqheight() > scroll_canvas.winfo_height() + 2
            _scroll_needed["value"] = needed
            if needed:
                if not v_scroll.winfo_ismapped():
                    v_scroll.pack(side=tk.RIGHT, fill=tk.Y)
            else:
                v_scroll.pack_forget()
                scroll_canvas.yview_moveto(0)
            scroll_canvas.configure(scrollregion=scroll_canvas.bbox("all"))

        settings_tab_state["update_scrollbar"] = _update_settings_scrollbar

        def _on_settings_wheel(e):
            if not _scroll_needed["value"]:
                return
            with contextlib.suppress(tk.TclError):
                scroll_canvas.yview_scroll(int(-1 * (e.delta / 120)), "units")
            return "break"

        def _bind_wheel_recursive(w: tk.Misc):
            with contextlib.suppress(tk.TclError):
                w.bind("<MouseWheel>", _on_settings_wheel, add="+")
            for child in w.winfo_children():
                _bind_wheel_recursive(child)

        dlg.after(10, lambda: _bind_wheel_recursive(dlg))

        frame = tk.Frame(scroll_canvas, bg=self.BG_CARD, padx=18, pady=12)
        win_id = scroll_canvas.create_window(0, 0, window=frame, anchor="nw")

        def _on_frame_cfg(_e):
            if scroll_canvas.winfo_exists():
                scroll_canvas.configure(scrollregion=scroll_canvas.bbox("all"))

        def _on_canvas_cfg(e):
            if scroll_canvas.winfo_exists():
                scroll_canvas.itemconfigure(win_id, width=max(1, e.width))
                _update_settings_scrollbar()

        frame.bind("<Configure>", _on_frame_cfg)
        scroll_canvas.bind("<Configure>", _on_canvas_cfg)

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
                _prev_ext_path = dlg_syntax_ext_var.get()
                dlg_syntax_ext_var.set(os.path.normpath(selected))
                merged, err = load_merged_syntax_specs(dlg_syntax_ext_var.get())
                if err:
                    dlg_syntax_ext_var.set(_prev_ext_path)
                    ModernDialog.show_warning(dlg, "定義読み込み警告", err)
                else:
                    ext_keys = [k for k, v in merged.items() if v.get("_external")]
                    new_keys = [k for k in merged if k not in ext_keys] + ext_keys
                    lang_select.set_values(new_keys, highlighted=ext_keys)
                    summary = syntax_specs_summary(merged)
                    update_syntax_summary(merged)
                    ModernDialog.show_success(
                        dlg, "外部シンタックス定義を読み込みました",
                        (summary or "外部定義は含まれていませんでした。")
                        + "\n\n「保存する」を押すと反映されます。",
                    )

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
            if dlg_backup_prompt_dismissed_var.get():
                return True
            default_bk = (
                get_user_backup_dir()
                if self.uses_user_settings_dir
                else os.path.join(self.app_base_dir, "backups")
            )
            choose_dir, dont_show_again = ModernDialog.ask_yes_no_with_checkbox(
                dlg,
                "バックアップフォルダの指定",
                "バックアップが有効ですが、保存先フォルダが指定されていません。\n"
                "バックアップ先フォルダを指定しますか？\n\n"
                f"※ 指定しない場合は既定フォルダ（{default_bk}）を使用します。",
                confirm_text="フォルダを指定",
                cancel_text="既定のまま続行",
                checkbox_text="以降表示しない（既定フォルダを使用）",
            )
            if dont_show_again:
                dlg_backup_prompt_dismissed_var.set(True)
                # 設定画面をキャンセルしても「以降表示しない」だけは残す
                self.backup_dir_prompt_dismissed = True
                self._set_setting("backup_dir_prompt_dismissed", "1")
            if choose_dir:
                selected_bk = filedialog.askdirectory(
                    parent=dlg, title="バックアップ保存先フォルダを選択"
                )
                if not selected_bk:
                    return False
                dlg_backup_dir_var.set(os.path.normpath(selected_bk))
            return True

        anchor_regex = tk.Label(
            frame,
            text="正規表現検索・置換",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 10, "bold"),
        )
        anchor_regex.pack(anchor="w", pady=(2, 8))

        regex_mode_row = tk.Frame(frame, bg=self.BG_CARD)
        lbl_reg_mode = tk.Label(
            regex_mode_row, text="正規表現の適用対象:", bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note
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

        def sync_regex_controls(*_args):
            is_on = dlg_regex_enabled_var.get()
            search_regex = regex_mode_to_key(dlg_regex_mode_var.get()) in (
                REGEX_MODE_SEARCH_ONLY,
                REGEX_MODE_BOTH,
            )
            lbl_reg_mode.config(fg=self.TEXT_SUB if is_on else "#94a3b8")
            regex_mode_select.set_enabled(is_on)
            chk_reg_m.set_enabled(is_on and search_regex)
            chk_reg_s.set_enabled(is_on and search_regex)
            chk_reg_i.set_enabled(is_on and search_regex)

        dlg_regex_mode_var.trace_add("write", sync_regex_controls)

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

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(8, 2))
        tk.Label(
            frame, text="検索・置換の既定条件", bg=self.BG_CARD,
            fg=self.TEXT_MAIN, font=("Meiryo UI", 10, "bold"),
        ).pack(anchor="w", pady=(2, 8))
        ModernCheckbutton(
            frame, text="サブフォルダも検索対象にする",
            variable=dlg_sub_var, bg_outer=self.BG_CARD, font=font_norm,
        ).pack(fill=tk.X, pady=(0, 4))
        for _lbl, _var, _opts in [
            ("読み込み文字コード:", dlg_encoding_var, self.ENCODING_OPTIONS),
            ("保存時の改行コード:", dlg_newline_var, self.NEWLINE_OPTIONS),
        ]:
            _row = tk.Frame(frame, bg=self.BG_CARD)
            _row.pack(fill=tk.X, pady=(0, 4))
            tk.Label(_row, text=_lbl, bg=self.BG_CARD, fg=self.TEXT_SUB,
                     font=font_note).pack(side=tk.LEFT, padx=(0, 6))
            ModernSelectBox(
                _row, variable=_var, values=_opts, bg_outer=self.BG_CARD,
                bg_field=self.BG_SURFACE, height=28, font=font_norm,
            ).pack(side=tk.LEFT, fill=tk.X, expand=True)
        for _lbl, _var in [
            ("ファイル名フィルタ:", dlg_filter_var),
            ("除外パターン:", dlg_exclude_var),
        ]:
            tk.Label(frame, text=_lbl, bg=self.BG_CARD, fg=self.TEXT_SUB,
                     font=font_note).pack(anchor="w")
            _fld = RoundedField(frame, bg_outer=self.BG_CARD, bg_field=self.BG_SURFACE,
                                radius=7, height=26)
            _fld.pack(fill=tk.X, pady=(2, 6))
            tk.Entry(_fld.inner, textvariable=_var, font=font_norm,
                     bg=self.BG_SURFACE, fg=self.TEXT_MAIN, bd=0,
                     highlightthickness=0).pack(fill=tk.BOTH, expand=True)

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(8, 2))
        tk.Label(
            frame, text="ファイル日付の保持", bg=self.BG_CARD,
            fg=self.TEXT_MAIN, font=("Meiryo UI", 10, "bold"),
        ).pack(anchor="w", pady=(2, 8))

        _date_sub_checks: list[ModernCheckbutton] = []

        def _sync_dlg_date_checks():
            is_on = dlg_all_dates_var.get()
            for _chk in _date_sub_checks:
                _chk.set_enabled(is_on)

        ModernCheckbutton(
            frame, text="ファイルの日付を保持する",
            variable=dlg_all_dates_var, bg_outer=self.BG_CARD, font=font_norm,
            command=_sync_dlg_date_checks,
        ).pack(fill=tk.X, pady=(0, 2))
        _date_row = tk.Frame(frame, bg=self.BG_CARD)
        _date_row.pack(fill=tk.X, padx=(18, 0), pady=(1, 6))
        for _txt, _var in [
            ("更新日時を保持", dlg_mtime_var), ("作成日時を保持", dlg_ctime_var),
            ("アクセス日時を保持", dlg_atime_var),
        ]:
            _chk = ModernCheckbutton(
                _date_row, text=_txt, variable=_var, bg_outer=self.BG_CARD,
                font=font_norm, width=150,
                enabled=bool(dlg_all_dates_var.get()),
            )
            _chk.pack(side=tk.LEFT, padx=(0, 4))
            _date_sub_checks.append(_chk)
        _sync_dlg_date_checks()

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(2, 6))

        anchor_storage = tk.Label(
            frame,
            text="自動保存・履歴・設定ファイル",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 10, "bold"),
        )
        anchor_storage.pack(anchor="w", pady=(2, 8))

        opt_sub_row = tk.Frame(frame, bg=self.BG_CARD)
        lbl_fmt = tk.Label(
            opt_sub_row, text="設定ファイルの保存形式:", bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note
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
        hist_row = tk.Frame(frame, bg=self.BG_CARD)
        lbl_hist = tk.Label(
            hist_row, text="履歴保存件数:", bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note
        )
        hist_field = RoundedField(
            hist_row,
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
            text="設定ファイルの保存先（任意）:",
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

        _startup_prefs = self._read_startup_prompt_prefs()
        dlg_startup_prompt_var = tk.BooleanVar(
            value=(
                _startup_prefs.get("skip_duplicate_config_prompt") != "1"
                and _startup_prefs.get("skip_user_config_prompt") != "1"
            )
        )
        reset_prompt_row = tk.Frame(frame, bg=self.BG_CARD)
        ModernCheckbutton(
            reset_prompt_row,
            text="起動時に設定ファイル選択ダイアログを表示する",
            variable=dlg_startup_prompt_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
        ).pack(side=tk.LEFT)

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
        ).pack(fill=tk.X, pady=(0, 2))
        tk.Label(
            frame,
            text="※ 上記以外のアプリ設定は、終了時に保存されます。自動保存を切ると保存済みの内容も削除されます。",
            bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note,
        ).pack(anchor="w", padx=(18, 0), pady=(0, 4))

        opt_sub_row.pack(fill=tk.X, pady=(0, 4))
        lbl_fmt.pack(side=tk.LEFT, padx=(0, 4))
        storage_fmt_select.pack(side=tk.LEFT)
        hist_row.pack(fill=tk.X, pady=(0, 4))
        lbl_hist.pack(side=tk.LEFT, padx=(0, 4))
        hist_field.pack(side=tk.LEFT)
        lbl_storage_path.pack(anchor="w")
        db_row.pack(fill=tk.X, pady=(2, 6))
        reset_prompt_row.pack(fill=tk.X, pady=(0, 6))
        sync_storage_controls()

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(2, 6))

        anchor_display = tk.Label(
            frame,
            text="表示・確認ダイアログ",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 10, "bold"),
        )
        anchor_display.pack(anchor="w", pady=(2, 8))

        tk.Label(
            frame,
            text="実行前の確認",
            bg=self.BG_CARD,
            fg=self.ACCENT_BLUE,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(6, 3))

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

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(8, 2))

        tk.Label(
            frame,
            text="テキスト欄の表示",
            bg=self.BG_CARD,
            fg=self.ACCENT_BLUE,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(6, 3))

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

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(8, 2))

        has_named_entities_file = bool(resolve_named_entities_json_path(self.app_base_dir))
        anchor_display.config(
            text=(
                "表示・確認ダイアログ・文字実体参照"
                if has_named_entities_file
                else "表示・確認ダイアログ・数値文字参照"
            )
        )
        tk.Label(
            frame,
            text=(
                "特殊文字の実体参照への変換"
                if has_named_entities_file
                else "特殊文字の数値文字参照への変換"
            ),
            bg=self.BG_CARD,
            fg=self.ACCENT_BLUE,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(6, 3))

        dlg_entity_mode_var = tk.StringVar(
            value=entity_key_to_label(
                self.entity_convert_mode if has_named_entities_file else ENTITY_MODE_NUMERIC
            )
        )

        entity_mode_row = tk.Frame(frame, bg=self.BG_CARD)
        lbl_entity_mode = tk.Label(
            entity_mode_row,
            text="変換方式:",
            bg=self.BG_CARD,
            fg=self.TEXT_SUB,
            font=font_note,
        )
        entity_mode_select = ModernSelectBox(
            entity_mode_row,
            variable=dlg_entity_mode_var,
            values=ENTITY_MODE_OPTIONS,
            bg_outer=self.BG_CARD,
            bg_field=self.BG_SURFACE,
            height=28,
            font=font_norm,
            enabled=bool(dlg_entity_convert_var.get() and has_named_entities_file),
        )

        entity_prompt_check: dict[str, ModernCheckbutton] = {}

        def sync_entity_convert_controls():
            is_on = dlg_entity_convert_var.get()
            if has_named_entities_file:
                lbl_entity_mode.config(fg=self.TEXT_SUB if is_on else "#94a3b8")
                entity_mode_select.set_enabled(is_on)
            if "check" in entity_prompt_check:
                entity_prompt_check["check"].set_enabled(is_on)
            if "choice" in entity_prompt_check:
                # 確認しない場合だけ、記憶する選択（変換する／しない）を触れる
                entity_prompt_check["choice"].set_enabled(
                    is_on and not dlg_entity_prompt_var.get()
                )

        def on_toggle_entity_convert():
            if dlg_entity_convert_var.get():
                agreed = ModernDialog.ask_yes_no(
                    dlg,
                    (
                        "【ご注意】特殊文字の変換について"
                        if has_named_entities_file
                        else "【ご注意】特殊文字の変換について"
                    ),
                    (
                        "文字実体参照変換・数値文字参照変換は実験的な機能であり、\n"
                        if has_named_entities_file
                        else "数値文字参照変換は実験的な機能であり、\n"
                    )
                    + "誤変換や予期しない書き換えにつながる危険性があります。\n\n"
                    "元の文字が書き換わることで、HTML以外の\n"
                    "ソースコードや設定ファイル、テキストなどでは構文エラー、\n"
                    "表示崩れ、検索・置換の一致ズレなどが起きるおそれがあります。\n\n"
                    "影響範囲を十分に理解したうえでご使用ください。\n"
                    "実行時は必ず事前バックアップを有効にし、置換前プレビューや\n"
                    "テスト用フォルダで結果を確認してください。\n\n"
                    "上記を理解したうえで有効にしますか？",
                    confirm_text="有効にする",
                    cancel_text="キャンセル",
                    variant="primary",
                    kind="warning",
                )
                if not agreed:
                    dlg_entity_convert_var.set(False)
            sync_entity_convert_controls()

        ModernCheckbutton(
            frame,
            text=(
                "特殊文字（機種依存文字）を文字実体参照へ変換する"
                if has_named_entities_file
                else "特殊文字（機種依存文字）を数値文字参照へ変換する"
            ),
            variable=dlg_entity_convert_var,
            bg_outer=self.BG_CARD,
            command=on_toggle_entity_convert,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 2))

        if has_named_entities_file:
            entity_mode_row.pack(fill=tk.X, padx=(18, 0), pady=(1, 4))
            lbl_entity_mode.pack(side=tk.LEFT, padx=(0, 6))
            entity_mode_select.pack(side=tk.LEFT, fill=tk.X, expand=True)
            tk.Label(
                frame,
                text="※ 既定は文字実体参照です。辞書収録外は数値文字参照を利用します。",
                bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note,
            ).pack(anchor="w", padx=(18, 0), pady=(0, 4))
        else:
            tk.Label(
                frame,
                text="※ 変換方式は数値文字参照です。",
                bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note,
            ).pack(anchor="w", padx=(18, 0), pady=(1, 4))

        sync_entity_convert_controls()

        entity_prompt_check["check"] = ModernCheckbutton(
            frame,
            text=(
                "入力時に、文字実体参照へ変換するか確認する"
                if has_named_entities_file
                else "入力時に、数値文字参照へ変換するか確認する"
            ),
            variable=dlg_entity_prompt_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
            enabled=bool(dlg_entity_convert_var.get()),
        )
        entity_prompt_check["check"].pack(fill=tk.X, padx=(18, 0), pady=(0, 2))
        entity_prompt_check["choice"] = ModernCheckbutton(
            frame,
            text="確認しない場合は、常に変換する（外すと常に変換しない）",
            variable=dlg_entity_choice_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
            enabled=bool(
                dlg_entity_convert_var.get() and not dlg_entity_prompt_var.get()
            ),
        )
        entity_prompt_check["choice"].pack(fill=tk.X, padx=(36, 0), pady=(0, 6))
        dlg_entity_prompt_var.trace_add(
            "write", lambda *_: sync_entity_convert_controls()
        )

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(8, 2))
        tk.Label(
            frame, text="表示全般", bg=self.BG_CARD, fg=self.ACCENT_BLUE,
            font=("Meiryo UI", 9, "bold"),
        ).pack(anchor="w", pady=(6, 3))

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
            syntax_row, text="シンタックスハイライトの言語:", bg=self.BG_CARD, fg=self.TEXT_SUB, font=font_note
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
            text="※ 外部シンタックス定義ファイルの読込・言語設定は「保存する」ボタンを押すまで反映されません。",
            bg=self.BG_CARD,
            fg="#b45309",
            font=font_note,
        )

        lbl_syn_summary = tk.Label(
            frame, text="", bg=self.BG_CARD, fg="#2563eb",
            font=font_note, justify=tk.LEFT, wraplength=560,
        )

        def update_syntax_summary(specs):
            summary = syntax_specs_summary(specs)
            lbl_syn_summary.config(
                text=("● " + summary) if summary else ""
            )

        update_syntax_summary(self.active_syntax_specs)
        _ext_keys = [
            k for k, v in self.active_syntax_specs.items() if v.get("_external")
        ]
        if _ext_keys:
            lang_select.set_values(
                [k for k in self.active_syntax_specs if k not in _ext_keys]
                + _ext_keys,
                highlighted=_ext_keys,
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
        lbl_syn_note.pack(anchor="w", pady=(0, 2))
        lbl_syn_summary.pack(anchor="w", pady=(0, 6))
        sync_syntax_controls()

        zero_row = tk.Frame(frame, bg=self.BG_CARD)
        zero_row.pack(fill=tk.X, pady=(0, 6))
        tk.Label(
            zero_row,
            text="置換箇所が0件だったファイルの行の扱い:",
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

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(8, 2))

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
        ).pack(fill=tk.X, pady=(0, 2))
        _hide_item_defs = [
            ("filter", "ファイル名フィルタ"), ("exclude", "除外フォルダ・パターン"),
            ("encoding", "読み込み文字コード"), ("newline", "保存時の改行コード"),
            ("dates", "ファイルの日付保持"),
        ]
        dlg_hide_vars = {
            key: tk.BooleanVar(value=key in self.beginner_hidden_items)
            for key, _lbl in _hide_item_defs
        }
        _hide_checks: list[ModernCheckbutton] = []

        def _sync_hide_checks():
            for _chk in _hide_checks:
                _chk.set_enabled(dlg_beginner_simple_var.get())

        ModernCheckbutton(
            frame,
            text="シンプル表示にする（下で選んだ項目をメイン画面から隠す）",
            variable=dlg_beginner_simple_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
            command=_sync_hide_checks,
        ).pack(fill=tk.X, pady=(0, 2))
        _hide_rows = []
        for _r in range(2):
            _row = tk.Frame(frame, bg=self.BG_CARD)
            _row.pack(fill=tk.X, padx=(18, 0), pady=(1, 6 if _r else 1))
            _hide_rows.append(_row)
        for _i, (_key, _lbl) in enumerate(_hide_item_defs):
            _chk = ModernCheckbutton(
                _hide_rows[_i // 3], text=_lbl, variable=dlg_hide_vars[_key],
                bg_outer=self.BG_CARD, font=font_norm, width=170,
                enabled=bool(dlg_beginner_simple_var.get()),
            )
            _chk.pack(side=tk.LEFT, padx=(0, 4))
            _hide_checks.append(_chk)

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(2, 6))

        anchor_backup = tk.Label(
            frame,
            text="置換前バックアップ設定（保存先・世代管理）",
            bg=self.BG_CARD,
            fg=self.TEXT_MAIN,
            font=("Meiryo UI", 10, "bold"),
        )
        anchor_backup.pack(anchor="w", pady=(2, 8))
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
            text="バックアップ保持世代数（0で無制限）:",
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
        bk_gens_row.pack(fill=tk.X, pady=(0, 2))
        ModernCheckbutton(
            frame,
            text="バックアップ保存先が未指定でも確認せず既定フォルダを使う",
            variable=dlg_backup_prompt_dismissed_var,
            bg_outer=self.BG_CARD,
            font=font_norm,
        ).pack(fill=tk.X, pady=(0, 6))
        sync_backup_controls(from_toggle=False)

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(0, 6))

        tk.Frame(frame, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X, pady=(8, 2))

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
            text="外部エディタの起動オプション引数（任意・{filepath} 指定可）:",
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
            text="外部エディタ実行コマンドのプレビュー:",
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
            errors: list[tuple[str, tk.Entry]] = []
            h_raw = dlg_hist_limit_var.get().strip()
            if not re.fullmatch(r"[0-9]+", h_raw) or not (1 <= int(h_raw) <= 1000):
                errors.append(("履歴保存件数は 1〜1000 の整数で入力してください。", hist_entry))
            g_raw = dlg_backup_gens_var.get().strip()
            if not re.fullmatch(r"[0-9]+", g_raw) or int(g_raw) > 100:
                errors.append(("保持世代数は 0〜100 の整数で入力してください。", bk_gens_entry))
            fs_raw = dlg_font_size_var.get().strip()
            if not re.fullmatch(r"[0-9]+", fs_raw) or not (8 <= int(fs_raw) <= 24):
                errors.append(("文字サイズは 8〜24 の整数で入力してください。", fs_entry))
            if errors:
                ModernDialog.show_warning(
                    dlg,
                    "確認",
                    "\n".join(f"・{msg}" for msg, _ in errors),
                )
                with contextlib.suppress(tk.TclError):
                    errors[0][1].focus_set()
                    errors[0][1].selection_range(0, tk.END)
                return

            if dlg_all_dates_var.get() and not (
                dlg_mtime_var.get() or dlg_ctime_var.get() or dlg_atime_var.get()
            ):
                ModernDialog.show_warning(
                    dlg, "確認",
                    "日付保持を有効にする場合は、少なくとも1つの日付項目を選択してください。",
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
            if dlg_syntax_enabled_var.get():
                merged_specs, syn_err = load_merged_syntax_specs(ext_path_val)
                if syn_err:
                    ModernDialog.show_warning(dlg, "確認", syn_err)
                    return
            else:
                merged_specs = dict(CUSTOM_SYNTAX_SPECS)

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

            if dlg_startup_prompt_var.get():
                self._reset_startup_prompt_prefs()

            self.sub_var.set(dlg_sub_var.get())
            if dlg_encoding_var.get() in self.ENCODING_OPTIONS:
                self.encoding_var.set(dlg_encoding_var.get())
            if dlg_newline_var.get() in self.NEWLINE_OPTIONS:
                self.newline_var.set(dlg_newline_var.get())
            self.filter_var.set(dlg_filter_var.get())
            self.exclude_var.set(dlg_exclude_var.get())

            self.beginner_mode = dlg_beginner_var.get()
            self.beginner_simple_mode = dlg_beginner_simple_var.get()
            self.beginner_hidden_items = {
                k for k, v in dlg_hide_vars.items() if v.get()
            }
            self._refresh_beginner_badges()
            self._apply_beginner_simple_mode()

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

            self.named_entities_json_path = resolve_named_entities_json_path(self.app_base_dir)
            self.named_entity_map = (
                load_named_entity_map(self.app_base_dir) if self.named_entities_json_path else {}
            )
            self.entity_convert_enabled = bool(dlg_entity_convert_var.get())
            self.entity_prompt_dismissed = not bool(dlg_entity_prompt_var.get())
            self.entity_prompt_choice = bool(dlg_entity_choice_var.get())
            if self.named_entities_json_path:
                self.entity_convert_mode = entity_mode_to_key(dlg_entity_mode_var.get())
            else:
                self.entity_convert_mode = ENTITY_MODE_NUMERIC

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
            self.backup_dir_prompt_dismissed = dlg_backup_prompt_dismissed_var.get()

            self.exec_option_enabled = enabled_var.get()
            self.exec_program_path = exe_var.get().strip()
            self.exec_extra_args = args_var.get().strip()
            self._exec_confirmed_key = (
                (
                    os.path.normcase(os.path.abspath(self.exec_program_path)),
                    self.exec_extra_args,
                )
                if self.exec_program_path
                else None
            )

            self._apply_editor_font_size()
            self._save_all_ui_state_now()
            if self.storage_consent_granted:
                self._write_storage_locator()
            self._set_status_safe(
                f"設定を保存しました: {self.storage_path}"
                if self.storage_consent_granted
                else "設定を反映しました（メモリ動作中）"
            )
            self._apply_beginner_simple_mode()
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
            text="保存する",
            command=save_and_close,
            bg_outer=self.BG_CARD,
            variant="primary",
            width=80,
            height=28,
            radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT, padx=(0, 6))

        def _on_dlg_destroy(ev=None):
            if ev is not None and ev.widget is not dlg:
                return
            if prev_grab is not None:
                with contextlib.suppress(tk.TclError):
                    if prev_grab.winfo_exists():
                        prev_grab.grab_set()
                        prev_grab.lift()
                        prev_grab.focus_set()

        dlg.bind("<Destroy>", _on_dlg_destroy, add="+")
        # --- 設定タブ: セクション単位で項目を独立表示する ---
        _tab_children = list(frame.pack_slaves())
        _tab_pack_info = {}
        for _child in _tab_children:
            try:
                _info = dict(_child.pack_info())
            except tk.TclError:
                _info = {}
            _info.pop("in", None)
            _tab_pack_info[_child] = _info
        _boundaries = [
            ("regex", anchor_regex),
            ("storage", anchor_storage),
            ("display", anchor_display),
            ("backup", anchor_backup),
        ]
        _tab_groups: dict[str, list[tk.Widget]] = {k: [] for k, _ in _boundaries}
        _current_key = "regex"
        _boundary_widgets = {w: k for k, w in _boundaries}
        for _child in _tab_children:
            if _child in _boundary_widgets:
                _current_key = _boundary_widgets[_child]
            _tab_groups[_current_key].append(_child)

        def _show_settings_tab(key: str):
            for _child in _tab_children:
                with contextlib.suppress(tk.TclError):
                    _child.pack_forget()
            for _child in _tab_groups.get(key, []):
                with contextlib.suppress(tk.TclError):
                    _child.pack(**_tab_pack_info.get(_child, {}))
            scroll_canvas.yview_moveto(0)
            frame.update_idletasks()
            scroll_canvas.configure(scrollregion=scroll_canvas.bbox("all"))
            _update = settings_tab_state.get("update_scrollbar")
            if callable(_update):
                _update()

        settings_tab_state["show"] = _show_settings_tab
        _jump_to_section("display")
        dlg.bind("<Escape>", lambda _e: dlg.destroy())
        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()

    # --- 複数ルールの連続置換（玄人向け） ---
    def _load_replace_rules(self) -> list[dict]:
        try:
            raw = json.loads(self._get_setting("replace_rules_json", "[]") or "[]")
        except (ValueError, TypeError):
            return []
        rules = []
        if isinstance(raw, list):
            for ent in raw[:200]:
                if isinstance(ent, dict) and isinstance(ent.get("before"), str):
                    rules.append({
                        "name": str(ent.get("name") or "ルール")[:80],
                        "before": ent["before"],
                        "after": str(ent.get("after") or ""),
                        "enabled": bool(ent.get("enabled", True)),
                    })
        return rules

    def _save_replace_rules(self, rules: list[dict]):
        self._set_setting("replace_rules_json", json.dumps(rules, ensure_ascii=False))

    def open_rules_dialog(self):
        if getattr(self, "_sequential_rules_active", False) or self.is_running:
            ModernDialog.show_warning(
                self.root, "確認", "処理の実行中はルール画面を開けません。"
            )
            return
        rules = self._load_replace_rules()
        dlg = tk.Toplevel(self.root)
        dlg.title("複数ルールの連続置換 - MultiTextReplacer")
        dlg.geometry("640x520")
        dlg.minsize(520, 420)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        apply_titlebar_color(dlg, self.BG_CARD)
        tk.Label(
            dlg, text="有効なルールを上から順に、チェック済みファイルへ連続実行します。",
            bg=self.BG_CARD, fg=self.TEXT_SUB, font=("Meiryo UI", 8),
        ).pack(anchor="w", padx=18, pady=(12, 6))
        listbox = tk.Listbox(
            dlg, font=("Meiryo UI", 9), bg=self.BG_SURFACE, fg=self.TEXT_MAIN,
            bd=0, highlightthickness=1, highlightbackground=self.BORDER_SOFT,
            selectbackground="#dbeafe", activestyle="none",
        )
        listbox.pack(fill=tk.BOTH, expand=True, padx=18)

        def refresh(select_idx: int | None = None):
            listbox.delete(0, tk.END)
            for i, r in enumerate(rules):
                mark = "有効" if r["enabled"] else "無効"
                first = r["before"].splitlines()[0][:30] if r["before"] else ""
                listbox.insert(tk.END, f"{i + 1}. [{mark}] {r['name']}：{first}")
            if select_idx is not None and 0 <= select_idx < len(rules):
                listbox.selection_set(select_idx)
                listbox.activate(select_idx)

        def selected() -> int | None:
            sel = listbox.curselection()
            return int(sel[0]) if sel else None

        def add_current():
            before = self.before_text.get("1.0", "end-1c")
            after = self.after_text.get("1.0", "end-1c")
            if not before:
                ModernDialog.show_warning(dlg, "確認", "検索するテキストが空です。")
                return
            rules.append({
                "name": f"ルール{len(rules) + 1}", "before": before,
                "after": after, "enabled": True,
            })
            self._save_replace_rules(rules)
            refresh(len(rules) - 1)

        def delete_rule():
            idx = selected()
            if idx is None:
                return
            if not ModernDialog.ask_yes_no(
                dlg, "ルール削除の確認",
                f"ルール「{rules[idx]['name']}」を削除しますか？",
                confirm_text="削除する", cancel_text="キャンセル",
                kind="warning",
            ):
                return
            del rules[idx]
            self._save_replace_rules(rules)
            refresh(min(idx, len(rules) - 1) if rules else None)

        def move(delta: int):
            idx = selected()
            if idx is None:
                return
            j = idx + delta
            if not (0 <= j < len(rules)):
                return
            rules[idx], rules[j] = rules[j], rules[idx]
            self._save_replace_rules(rules)
            refresh(j)

        def toggle_enabled():
            idx = selected()
            if idx is None:
                return
            rules[idx]["enabled"] = not rules[idx]["enabled"]
            self._save_replace_rules(rules)
            refresh(idx)

        def load_rule(_e=None):
            idx = selected()
            if idx is None:
                return
            if not self._confirm_overwrite_editor(
                [(self.before_text, rules[idx]["before"]),
                 (self.after_text, rules[idx]["after"])],
                "ルールの読み込み",
            ):
                return
            self._replace_text_widget_content(self.before_text, rules[idx]["before"])
            self._replace_text_widget_content(self.after_text, rules[idx]["after"])
            self.status_msg_var.set(f"ルール「{rules[idx]['name']}」を読み込みました")

        listbox.bind("<Double-Button-1>", load_rule)

        btn_row = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=10)
        btn_row.pack(fill=tk.X)
        for text, cmd in [
            ("現在の入力を追加", add_current), ("削除", delete_rule),
            ("上へ", lambda: move(-1)), ("下へ", lambda: move(1)),
            ("有効/無効", toggle_enabled), ("読み込む", load_rule),
        ]:
            RoundedButton(
                btn_row, text=text, command=cmd, bg_outer=self.BG_CARD,
                variant="secondary", width=104, height=28, radius=7,
                font=("Meiryo UI", 8),
            ).pack(side=tk.LEFT, padx=(0, 6))

        bottom = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=10)
        bottom.pack(side=tk.BOTTOM, fill=tk.X)

        def run_rules():
            active = [r for r in rules if r["enabled"] and r["before"]]
            if not active:
                ModernDialog.show_warning(dlg, "確認", "有効なルールがありません。")
                return
            if not any(info.get("checked") for info in self.item_data.values()):
                ModernDialog.show_warning(
                    dlg, "確認", "先に検索して、対象ファイルにチェックを入れてください。"
                )
                return
            if not ModernDialog.ask_yes_no(
                dlg, "連続置換の確認",
                f"有効な{len(active)}件のルールを上から順に実行します。\n"
                "※ 実行中はプレビュー・実行確認・各種警告を省略します。\n"
                "※ 正規表現・文字コード・改行・日付保持は、現在の共通設定を全ルールに適用します。\n\nよろしいですか？",
                confirm_text="連続実行する", cancel_text="キャンセル",
            ):
                return
            dlg.destroy()
            self._run_replace_rules_sequentially(active)

        RoundedButton(
            bottom, text="連続実行する", command=run_rules, bg_outer=self.BG_CARD,
            variant="primary", width=130, height=30, radius=8,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT)
        RoundedButton(
            bottom, text="閉じる", command=dlg.destroy, bg_outer=self.BG_CARD,
            variant="secondary", width=90, height=30, radius=8,
        ).pack(side=tk.RIGHT, padx=(0, 8))
        refresh(0 if rules else None)
        dlg.bind("<Escape>", lambda _e: dlg.destroy())
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()

    # 連続置換は通常の置換経路をルールごとに順番に回す方式。
    # 前提と注意:
    # - 対象は開始時点でチェックされていたファイルだけに固定する
    #   （全行再チェックすると未チェックファイルまで書き換わる）。
    # - 実行中は検索／置換欄を編集ロックし、設定・プリセット・
    #   チェック変更も禁止する（合間の変更が次ルールへ混入するため）。
    # - プレビュー／実行確認は一時的に無効化し、終了時・途中終了時の
    #   どちらでも元の入力と設定へ復元して保存し直す。
    # - キャンセル時は次ルールへ進まず全体を中止する。
    # - 完了後に Undo 履歴をリセットする（ルール書き換えを遡らせない）。
    def _run_replace_rules_sequentially(self, active_rules: list[dict]):
        orig_before = self.before_text.get("1.0", "end-1c")
        orig_after = self.after_text.get("1.0", "end-1c")
        orig_preview = self.preview_before_replace
        orig_confirm = self.confirm_replace
        # 開始時点でチェックされていたファイルだけを対象にする
        target_iids = [
            iid for iid in self.tree.get_children()
            if iid in self.item_data and self.item_data[iid].get("checked")
        ]
        self.preview_before_replace = False
        self.confirm_replace = False
        self._sequential_rules_active = True
        self._sequential_orig = (orig_before, orig_after, orig_preview, orig_confirm)
        for _editor in (self.before_text, self.after_text):
            with contextlib.suppress(tk.TclError):
                _editor.config(state=tk.DISABLED)
        state = {"idx": 0, "aborted": False}

        def finish():
            self._sequential_rules_active = False
            self.preview_before_replace = orig_preview
            self.confirm_replace = orig_confirm
            for _editor in (self.before_text, self.after_text):
                with contextlib.suppress(tk.TclError):
                    _editor.config(state=tk.NORMAL)
            self._replace_text_widget_content(self.before_text, orig_before)
            self._replace_text_widget_content(self.after_text, orig_after)
            for _editor in (self.before_text, self.after_text):
                with contextlib.suppress(tk.TclError):
                    _editor.edit_reset()
            self._save_all_ui_state_now()
            if state["aborted"]:
                self.status_msg_var.set("複数ルールの連続置換を中止しました")
            else:
                self.status_msg_var.set(
                    f"複数ルールの連続置換が完了しました（{len(active_rules)}件）"
                )

        def step():
            if self.is_running:
                self.root.after(200, step)
                return
            if state["idx"] > 0 and self.stop_event.is_set():
                state["aborted"] = True
                finish()
                return
            if state["idx"] >= len(active_rules):
                finish()
                return
            rule = active_rules[state["idx"]]
            state["idx"] += 1
            self._sequential_rechecking = True
            try:
                for iid in target_iids:
                    if iid in self.item_data:
                        self._toggle_check(iid, True)
            finally:
                self._sequential_rechecking = False
            self._replace_text_widget_content(self.before_text, rule["before"])
            self._replace_text_widget_content(self.after_text, rule["after"])
            self.status_msg_var.set(
                f"連続置換 {state['idx']}/{len(active_rules)}：{rule['name']}"
            )
            self.stop_event.clear()
            self.start_replace(_from_preview=True)
            if not self.is_running:
                # 確認ダイアログ等で中止された場合は次ルールへ進まない
                state["aborted"] = True
                finish()
                return
            self.root.after(300, step)

        step()

    def _license_file_path(self):
        for name in ("LICENSE", "LICENSE.txt", "LICENSE.md", "LICENCE", "COPYING"):
            path = os.path.join(self.app_base_dir, name)
            if os.path.isfile(path):
                return path
        try:
            for name in sorted(os.listdir(self.app_base_dir)):
                if name.upper().startswith(("LICENSE-", "LICENSE_", "LICENCE-")):
                    path = os.path.join(self.app_base_dir, name)
                    if os.path.isfile(path):
                        return path
        except OSError:
            pass
        return None

    # ライセンス項目は LICENSE 系ファイルがあるときだけ表示する。
    # メニューを開くたびに再判定するため、起動後にファイルを置いても
    # 次に開いたときから出てくる。項目リストは実体を直接書き換える
    # （ModernMenuBar は同じリスト参照を保持している前提）。
    def _refresh_license_menu_item(self):
        items = getattr(self, "_help_menu_items", None)
        if items is None:
            return
        exists = self._license_file_path() is not None
        has_item = any(
            item.get("label") == "ライセンスファイルを表示" for item in items
        )
        if exists and not has_item:
            # 「このアプリについて」の直前（区切り線の前）へ挿入
            idx = next(
                (i for i, item in enumerate(items)
                 if item.get("label", "").startswith("このアプリについて")),
                len(items),
            )
            items.insert(
                max(0, idx - 1),
                {"label": "ライセンスファイルを表示",
                 "command": self.show_license_dialog},
            )
        elif not exists and has_item:
            items[:] = [
                item for item in items
                if item.get("label") != "ライセンスファイルを表示"
            ]

    def _on_menu_before_open(self):
        self._capture_focused_editable()
        self._refresh_license_menu_item()

    def show_license_dialog(self):
        path = self._license_file_path()
        if path is None:
            ModernDialog.show_error(
                self.root, "エラー",
                "ライセンスファイル（LICENSE）が見つかりません。",
            )
            return
        try:
            with open(path, "rb") as fh:
                raw = fh.read(2 * 1024 * 1024)
            text = raw.decode("utf-8", errors="replace")
        except OSError as exc:
            ModernDialog.show_error(
                self.root, "エラー",
                f"ライセンスファイルを読み込めませんでした。\n{exc}",
            )
            return
        dlg = tk.Toplevel(self.root)
        dlg.title("ライセンス - MultiTextReplacer")
        dlg.geometry("680x600")
        dlg.minsize(480, 360)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        body_frame = tk.Frame(dlg, bg=self.BG_CARD)
        body_frame.pack(fill=tk.BOTH, expand=True, padx=14, pady=14)
        body = tk.Text(
            body_frame, wrap=tk.WORD, font=("Consolas", 9),
            bg=self.BG_CARD, fg=self.TEXT_MAIN,
            bd=0, highlightthickness=0, padx=10, pady=8,
        )
        scrollbar = ModernScrollbar(
            body_frame, orient=tk.VERTICAL, command=body.yview,
            bg_track=self.BG_CARD, thickness=9, always_show=True,
        )
        body.config(yscrollcommand=scrollbar.set)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        body.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        body.insert("1.0", text)
        body.config(state=tk.DISABLED)
        btn_row = tk.Frame(dlg, bg=self.BG_CARD)
        btn_row.pack(fill=tk.X, padx=14, pady=(0, 14))
        RoundedButton(
            btn_row, text="閉じる", command=dlg.destroy,
            bg_outer=self.BG_CARD, variant="primary",
            width=96, height=30, radius=7,
            font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT)
        dlg.bind("<Escape>", lambda _e: dlg.destroy())
        dlg.grab_set()
        dlg.focus_force()

    def show_help_dialog(self):
        sections = [
            (
                "基本",
                "【基本的な使い方】\n"
                "1.「検索対象と条件」で対象フォルダ・フィルタ・除外パターン・文字コードを指定します。\n"
                "2.「検索するテキスト」「置き換えるテキスト」に複数行テキストを入力します。\nCtrl+Tabで2つの欄を行き来できます。\n"
                "3.「対象ファイルを検索」で一致ファイルを抽出し、\n「一括置換を実行」で置換します。\nプレビュー表示がONの場合は先に差分画面が開きます。\n\n"
                "【プレビュー・大量ファイル】\n"
                "・置換前プレビューは先頭1000ファイルまで表示します。\n"
                "・検索・プレビュー・置換・復元はバックグラウンドで実行され、\nウェイト画面からキャンセルできます。\n\n"
                "【ドラッグ＆ドロップ（D&D）】\n"
                "・フォルダ／ファイルをドロップすると、フォルダ指定や一覧追加、\nテキスト読込ができます。\n",
            ),
            (
                "ショートカット",
                "【キーボードショートカット】\n"
                "・F5：対象ファイルを検索\n"
                "・Ctrl + R：一括置換を実行\n"
                "・Ctrl + N：新規作業\n"
                "・Ctrl + S：作業ログを書き出す\n"
                "・F1：操作ガイドを開く\n"
                "・Ctrl + Tab：検索／置換テキスト欄のフォーカス切替\n"
                "・確認ダイアログ：← → キーやTabでボタン移動、\nEnterで選択中のボタンを実行、Escでキャンセル\n\n"
                "【一覧の操作】\n"
                "・Delete：選択中の行をリストから除外（確認あり）\n"
                "・Ctrl + A / Ctrl + I：全行選択 / 選択状態の反転\n"
                "・Ctrl + Shift + A / I：全チェック / チェック反転\n"
                "・Space：選択中すべての行のチェックを一括切替\n"
                "・Shift + クリック：範囲内のチェックを一括切替\n"
                "・Ctrl + クリック：複数行を選択",
            ),
            (
                "設定・機能",
                "【設定画面】\n"
                "・「表示／検索・置換／保存・履歴／バックアップ・連携」のタブで切り替えます。\n内容が見切れる場合だけスクロールバーが表示されます。\n"
                "・正規表現は適用対象（検索のみ／置換後のみ／両方）とMULTILINE・DOTALL・IGNORECASEを設定できます。\n"
                "・機種依存文字の実体参照変換は毎回確認され、\n止めたい場合だけチェックを入れて選択を覚えます。\n\n"
                "【文字コード】\n"
                "・UTF-8 / UTF-8(BOM付) / Shift_JIS(CP932) / EUC-JP / UTF-16に対応し、\n自動判別も行えます。\n\n"
                "【複数ルールの連続置換】\n"
                "・『ツール』→『複数ルールの連続置換...』で、\n検索／置換の組み合わせをルールとして保存し、\n順序変更や有効／無効の切り替えができます。\n連続実行では有効なルールを上から順に、チェック済みファイルへ適用します。\n\n"
                "【プリセット・履歴】\n"
                "・プリセットには検索・置換テキストに加え、\n正規表現設定と日付保持設定も保存されます。\n"
                "・入力履歴は右クリックメニューから読み込め、\n「入力履歴をすべて削除」もできます。\n\n"
                "【表示のカスタマイズ】\n"
                "・シンタックスハイライトと外部JSON定義、文字サイズ、\n絵文字・特殊文字の強調表示を設定できます。\n"
                "・絵文字の直接入力はIMEの仕様上うまくいかないため、\nコピー＆ペーストで入力してください。\n",
            ),
            (
                "バックアップ他",
                "【バックアップ・復元】\n"
                "・既定でバックアップが有効で、\n相対パスを維持してバックアップフォルダに保存されます。\n"
                "・「バックアップから復元...」から世代やファイル単位で復元できます。\n\n"
                "【レクチャーモード】\n"
                "・『ヘルプ』→『レクチャーモード』から、\nプリセット・検索・プレビュー・置換・復元の流れを体験できます。\n\n"
                "【ビギナーサポート】\n"
                "・ビギナーモードON時は各項目横にヘルプバッジが表示され、\nクリックすると解説が開きます。\n"
                "・シンプル表示を有効にすると、\n設定で選んだ項目（フィルタ・除外・文字コード・改行・日付保持）をメイン画面から隠せます。\n隠した項目の値はそのまま有効なので、\n条件が効いている場合はステータス欄に表示されます。\n\n"
                "【特殊文字の実体参照変換】\n"
                "・実験的な機能であり、誤変換や予期しない書き換えの危険性があります。\nHTML以外では構文エラーや表示崩れ、\n検索・置換の一致ズレが起きるおそれがあります。\n"
                "・実行時は事前バックアップを有効にし、\n置換前プレビューやテスト用フォルダで結果を確認してください。\n",
            ),
        ]

        dlg = tk.Toplevel(self.root)
        dlg.title("操作ガイド - MultiTextReplacer")
        dlg.geometry("680x600")
        dlg.minsize(520, 420)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(self.root)
        apply_titlebar_color(dlg, self.BG_CARD)

        nav_row = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=10)
        nav_row.pack(fill=tk.X)
        tk.Label(
            nav_row, text="カテゴリ:", bg=self.BG_CARD, fg=self.TEXT_SUB,
            font=("Meiryo UI", 8),
        ).pack(side=tk.LEFT, padx=(0, 8))
        tk.Frame(dlg, height=1, bg=self.BORDER_SOFT).pack(fill=tk.X)

        body_frame = tk.Frame(dlg, bg=self.BG_CARD)
        body_frame.pack(fill=tk.BOTH, expand=True)
        body = tk.Text(
            body_frame, wrap=tk.WORD, font=("Meiryo UI", 9),
            bg=self.BG_CARD, fg=self.TEXT_MAIN,
            bd=0, highlightthickness=0, padx=22, pady=16, spacing1=2, spacing2=2, spacing3=4,
        )
        guide_scrollbar = ModernScrollbar(
            body_frame, orient=tk.VERTICAL, command=body.yview,
            bg_track=self.BG_CARD, thickness=9, always_show=False,
        )
        body.config(yscrollcommand=guide_scrollbar.set)
        guide_scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        body.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        bottom = tk.Frame(dlg, bg=self.BG_CARD, padx=18, pady=10)
        bottom.pack(side=tk.BOTTOM, fill=tk.X)
        RoundedButton(
            bottom, text="閉じる", command=dlg.destroy,
            bg_outer=self.BG_CARD, variant="primary",
            width=110, height=30, radius=8, font=("Meiryo UI", 9, "bold"),
        ).pack(side=tk.RIGHT)

        nav_buttons: dict[int, RoundedButton] = {}

        def show_section(idx: int):
            body.config(state=tk.NORMAL)
            body.delete("1.0", tk.END)
            body.tag_configure("guide", lmargin1=0, lmargin2=18)
            body.insert("1.0", sections[idx][1], "guide")
            body.config(state=tk.DISABLED)
            for i, btn in nav_buttons.items():
                btn.set_variant("primary" if i == idx else "subtle")

        for i, (label, _text) in enumerate(sections):
            btn = RoundedButton(
                nav_row, text=label,
                command=lambda idx=i: show_section(idx),
                bg_outer=self.BG_CARD, variant="subtle",
                width=122, height=30, radius=8, font=("Meiryo UI", 9),
            )
            btn.pack(side=tk.LEFT, padx=(0, 6))
            nav_buttons[i] = btn
        show_section(0)
        dlg.bind("<Escape>", lambda _e: dlg.destroy())
        dlg.update_idletasks()
        px = self.root.winfo_rootx() + (self.root.winfo_width() - dlg.winfo_width()) // 2
        py = self.root.winfo_rooty() + (self.root.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.lift()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()
        dlg.focus_set()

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
            "  UTF-8 / UTF-8(BOM付) / Shift_JIS(CP932) / EUC-JP / UTF-16\n\n"
            "------------------------------------------------------------\n"
            "【LICENSE】\n"
            f"Copyright (c) 2016-{current_year} しくいちの散歩道\n"
            "作者名 : しくいち\n"
            "連絡先 : software@491mhz.net\n\n"
            "リポジトリ : https://github.com/shikuichi/MultiTextReplacer\n\n"
            "本ソフトウェアは GNU General Public License v3 (GPLv3) に基づき配布しています。\n"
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

    def _cleanup_migrated_bak_files(self):
        if not self._migrated_bak_paths:
            return
        active_storage_norm = (
            os.path.normcase(os.path.realpath(os.path.abspath(self.storage_path)))
            if getattr(self, "storage_path", "")
            else ""
        )
        for bak_path in list(self._migrated_bak_paths):
            if not bak_path or not os.path.isfile(bak_path):
                continue
            try:
                bak_real = os.path.normcase(os.path.realpath(os.path.abspath(bak_path)))
                if active_storage_norm and bak_real == active_storage_norm:
                    continue
                self._safe_remove_file_with_retry(bak_path)
            except OSError:
                pass
        self._migrated_bak_paths.clear()

    def _register_aux_worker(self, thread):
        workers = getattr(self, "_aux_worker_threads", None)
        if workers is None:
            workers = self._aux_worker_threads = []
        workers[:] = [t for t in workers if t.is_alive()]
        workers.append(thread)

    def on_exit(self):
        if getattr(self, "_exiting", False):
            return
        self._exiting = True
        try:
            self._on_exit_impl()
        finally:
            self._exiting = False

    def _on_exit_impl(self):
        if getattr(self, "_sequential_rules_active", False):
            if not ModernDialog.ask_yes_no(
                self.root,
                "終了の確認",
                "複数ルールの連続置換を実行中です。中断して終了しますか？",
                confirm_text="中断して終了",
                cancel_text="続ける",
                kind="warning",
            ):
                return
            self.stop_event.set()
            worker = getattr(self, "_worker_thread", None)
            if worker is not None and worker.is_alive():
                _deadline = time.monotonic() + 15
                while worker.is_alive() and time.monotonic() < _deadline:
                    worker.join(timeout=0.1)
                    with contextlib.suppress(tk.TclError):
                        self.root.update()
                if worker.is_alive():
                    ModernDialog.show_warning(
                        self.root, "終了できません",
                        "処理の終了を待っていますが、まだ完了していません。",
                    )
                    return
            # 一時値のまま保存しないよう元の入力・設定へ戻す
            orig = getattr(self, "_sequential_orig", None)
            self._sequential_rules_active = False
            if orig:
                for _editor in (self.before_text, self.after_text):
                    with contextlib.suppress(tk.TclError):
                        _editor.config(state=tk.NORMAL)
                self._replace_text_widget_content(self.before_text, orig[0])
                self._replace_text_widget_content(self.after_text, orig[1])
                self.preview_before_replace = orig[2]
                self.confirm_replace = orig[3]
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
            worker = getattr(self, "_worker_thread", None)
            if worker is not None and worker.is_alive():
                # 書き込み途中でプロセスを落とさないよう終了を待つ
                _deadline = time.monotonic() + 15
                while worker.is_alive() and time.monotonic() < _deadline:
                    worker.join(timeout=0.1)
                    with contextlib.suppress(tk.TclError):
                        self.root.update()
                if worker.is_alive():
                    ModernDialog.show_warning(
                        self.root,
                        "終了できません",
                        "処理の終了を待っていますが、まだ完了していません。\n"
                        "しばらく待ってから再度終了してください。",
                    )
                    return
        aux = [t for t in getattr(self, "_aux_worker_threads", []) if t.is_alive()]
        if aux:
            if not ModernDialog.ask_yes_no(
                self.root, "終了の確認",
                "プレビュー作成または復元を実行中です。完了を待って終了しますか？",
                confirm_text="待って終了", cancel_text="続ける", kind="warning",
            ):
                return
            _deadline = time.monotonic() + 15
            while any(t.is_alive() for t in aux) and time.monotonic() < _deadline:
                for t in aux:
                    t.join(timeout=0.05)
                with contextlib.suppress(tk.TclError):
                    self.root.update()
            if any(t.is_alive() for t in aux):
                ModernDialog.show_warning(
                    self.root, "終了できません",
                    "処理の終了を待っていますが、まだ完了していません。\nしばらく待ってから再度終了してください。",
                )
                return
        self.lecture.cleanup_all()
        self._save_all_ui_state_now()
        if self.storage_consent_granted:
            self._write_storage_locator()
        self._cleanup_migrated_bak_files()
        with contextlib.suppress(tk.TclError):
            self.root.destroy()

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
            {
                "label": "入力履歴をすべて削除...",
                "command": self._clear_all_history,
            },
            {"type": "separator"},
            {
                "label": "入力内容をクリア",
                "command": lambda: (
                    self._replace_text_widget_content(target_widget, "")
                    if self._confirm_overwrite_editor(
                        [(target_widget, "")], "入力内容のクリア"
                    )
                    else None
                ),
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
            if self._confirm_overwrite_editor(
                [(widget, content)], "テキストファイルからの読込"
            ):
                self._replace_text_widget_content(widget, content)
        else:
            ModernDialog.show_error(
                self.root, "エラー", "ファイルの文字コードを判別できませんでした。"
            )

    def clear_file_list(self):
        self.tree.delete(*self.tree.get_children())
        self.item_data.clear()
        self._item_path_index.clear()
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
    def _looks_like_binary_file(filepath: str, sample_bytes: int = 8192) -> bool:
        try:
            with open(filepath, "rb") as bf:
                chunk = bf.read(sample_bytes)
            if not chunk:
                return False
            if chunk.startswith((b"\xff\xfe", b"\xfe\xff")):
                return False  # UTF-16 (BOM付) はテキストとして扱う
            if b"\x00" in chunk:
                return True
            return False
        except OSError:
            return True

    def _read_file_with_encoding(
        self, filepath: str, enc_option: str
    ) -> tuple[str | None, str | None]:
        if self._looks_like_binary_file(filepath):
            return None, None
        try:
            if os.path.getsize(filepath) > 256 * 1024 * 1024:
                return None, None
            with open(filepath, "rb") as bf:
                raw = bf.read()
        except OSError:
            return None, None

        if raw.startswith((b"\xff\xfe", b"\xfe\xff")):
            # UTF-16 BOM付。書戻しは utf-16（LE+BOM）で内容を保持する
            try:
                return raw.decode("utf-16"), "utf-16"
            except UnicodeDecodeError:
                return None, None

        if enc_option == "自動判別":
            # BOM がある場合のみ utf-8-sig とし、BOMなし UTF-8 へ BOM を付加しない
            utf8_enc = "utf-8-sig" if raw.startswith(b"\xef\xbb\xbf") else "utf-8"
            try:
                return raw.decode(utf8_enc), utf8_enc
            except UnicodeDecodeError:
                pass
            # CP932/EUC-JPは先勝ちにせず、両方デコードしてスコアで判定する
            # （EUC-JPがCP932で半角カナ混じりに読めてしまう誤判定防止）
            best: tuple[float, str, str] | None = None
            for enc in ("cp932", "euc_jp"):
                try:
                    text = raw.decode(enc)
                except (UnicodeDecodeError, LookupError):
                    continue
                if "\ufffd" in text:
                    continue
                score = _score_japanese_decode(text, raw, enc)
                if best is None or score > best[0]:
                    best = (score, text, enc)
            if best is not None:
                return best[1], best[2]
            return None, None

        enc_map = {
            "UTF-8": ["utf-8"],
            "UTF-8 (BOM付)": ["utf-8-sig"],
            "Shift_JIS (CP932)": ["cp932"],
            "EUC-JP": ["euc_jp"],
            "UTF-16": ["utf-16"],
        }
        for enc in enc_map.get(enc_option, ["utf-8", "cp932"]):
            try:
                return raw.decode(enc), enc
            except (UnicodeDecodeError, LookupError):
                continue
        return None, None

    def _detect_original_newline(self, text: str) -> str:
        # 混在改行でも最頻の改行を採用し、1箇所の CRLF で全文を統一しない
        crlf = text.count("\r\n")
        lf = text.count("\n") - crlf
        cr = text.count("\r") - crlf
        counts = [("\r\n", crlf), ("\n", lf), ("\r", cr)]
        best_nl, best_count = max(counts, key=lambda kv: kv[1])
        return best_nl if best_count > 0 else "\r\n"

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
            pass
        else:
            self.btn_search.set_state(tk.NORMAL)
            self.btn_replace.set_state(tk.NORMAL)
            self.btn_search_stop.set_state(tk.DISABLED)
            self.btn_replace_stop.set_state(tk.DISABLED)
            pass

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

    def _current_search_conditions(self) -> dict:
        return {
            "対象フォルダ": self.dir_var.get().strip(),
            "ファイル名フィルタ": self.filter_var.get(),
            "除外パターン": self.exclude_var.get(),
            "サブフォルダ": bool(self.sub_var.get()),
            "読み込み文字コード": self.encoding_var.get(),
            "検索するテキスト": self.before_text.get("1.0", "end-1c"),
            "正規表現": (
                bool(self.regex_enabled),
                regex_mode_to_key(self.regex_mode),
                bool(self.regex_multiline),
                bool(self.regex_dotall),
                bool(self.regex_ignorecase),
            ),
        }

    def _stale_search_changes(self) -> list[str]:
        if not self._search_snapshot or not self.item_data:
            return []
        current = self._current_search_conditions()
        return [
            key
            for key, value in self._search_snapshot.items()
            if current.get(key) != value
        ]

    # ウェイト画面は「応答なし」判定対策でもある。重い処理は必ず
    # バックグラウンドへ逃がし、UIスレッドはイベントループを回し続ける。
    # キャンセルは stop_event 経由でファイル単位に確認する協調方式で、
    # スレッドを強制終了はしない（書き込み途中の破損を避けるため）。
    def _show_wait_dialog(self, title: str, message: str, on_cancel=None):
        """処理中のウェイト画面（キャンセル可）を表示し、(dlg, label_var, close) を返す"""
        host = self.root
        dlg = tk.Toplevel(host)
        dlg.title(title)
        dlg.geometry("420x170")
        dlg.resizable(False, False)
        dlg.configure(bg=self.BG_CARD)
        dlg.transient(host)
        apply_titlebar_color(dlg, self.BG_CARD)
        frame = tk.Frame(dlg, bg=self.BG_CARD, padx=20, pady=16)
        frame.pack(fill=tk.BOTH, expand=True)
        tk.Label(
            frame, text=title, bg=self.BG_CARD, fg=self.TEXT_MAIN,
            font=("Meiryo UI", 10, "bold"),
        ).pack(anchor="w", pady=(0, 6))
        label_var = tk.StringVar(value=message)
        tk.Label(
            frame, textvariable=label_var, bg=self.BG_CARD, fg=self.TEXT_SUB,
            font=("Meiryo UI", 9), wraplength=380, justify=tk.LEFT,
        ).pack(anchor="w", pady=(0, 12))
        bar = ttk.Progressbar(
            frame, mode="indeterminate", style="Modern.Horizontal.TProgressbar"
        )
        bar.pack(fill=tk.X, pady=(0, 12))
        bar.start(12)
        if on_cancel is not None:
            RoundedButton(
                frame, text="キャンセル", command=on_cancel,
                bg_outer=self.BG_CARD, variant="secondary",
                width=96, height=28, radius=7,
            ).pack(side=tk.RIGHT)
        dlg.protocol("WM_DELETE_WINDOW", on_cancel if on_cancel else (lambda: None))
        dlg.update_idletasks()
        px = host.winfo_rootx() + (host.winfo_width() - dlg.winfo_width()) // 2
        py = host.winfo_rooty() + (host.winfo_height() - dlg.winfo_height()) // 2
        dlg.geometry(f"+{max(20, px)}+{max(20, py)}")
        dlg.deiconify()
        dlg.lift()
        _prev_grab = None
        with contextlib.suppress(tk.TclError):
            _prev_grab = dlg.grab_current()
        with contextlib.suppress(tk.TclError):
            dlg.grab_set()

        def close_wait():
            with contextlib.suppress(tk.TclError):
                bar.stop()
            with contextlib.suppress(tk.TclError):
                if dlg.winfo_exists():
                    dlg.grab_release()
                    dlg.destroy()
            if _prev_grab is not None:
                with contextlib.suppress(tk.TclError):
                    if _prev_grab.winfo_exists():
                        _prev_grab.grab_set()
                        _prev_grab.lift()

        return dlg, label_var, close_wait

    def _schedule_wait_dialog(self, title: str, message: str, on_cancel=None, delay_ms: int = 400):
        """少し待つ場合だけウェイト画面を出す（瞬時に終わる処理では出さない）"""
        state: dict = {"close": None, "after_id": None, "done": False}

        def _show():
            if state["done"]:
                return
            _dlg, _label, close_wait = self._show_wait_dialog(title, message, on_cancel)
            state["close"] = close_wait
            self._active_wait_label = _label

        state["after_id"] = self.root.after(delay_ms, _show)

        def close_scheduled():
            state["done"] = True
            if state["after_id"] is not None:
                with contextlib.suppress(tk.TclError):
                    self.root.after_cancel(state["after_id"])
                state["after_id"] = None
            if state["close"] is not None:
                state["close"]()
                state["close"] = None
            self._active_wait_label = None

        self._active_wait_close = close_scheduled
        return close_scheduled

    def _close_active_wait(self):
        close = getattr(self, "_active_wait_close", None)
        self._active_wait_close = None
        if callable(close):
            close()

    def _confirm_stale_search(self) -> bool:
        """検索後に条件が変わっていたら警告し、続行してよいか返す"""
        if getattr(self, "_sequential_rules_active", False):
            return True
        changed = self._stale_search_changes()
        if not changed:
            return True
        return ModernDialog.ask_yes_no(
            self.root,
            "検索条件が変更されています",
            "検索後に以下の条件が変更されています。\n"
            "一覧は検索時点の対象ファイルのままです。\n\n"
            f"・変更された条件: {'、'.join(changed)}\n\n"
            "このまま現在の条件で置換を続けますか？\n"
            "（キャンセルして再検索することを推奨します）",
            kind="warning",
            confirm_text="このまま続行",
            cancel_text="中止する",
        )

    def start_search(self):
        if getattr(self, "_sequential_rules_active", False):
            ModernDialog.show_warning(self.root, "確認", "連続置換の実行中は検索を開始できません。")
            return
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

        self._pending_search_history = (
            normalized_dir, self.filter_var.get(), self.exclude_var.get(), search_str
        )
        self._load_history_to_combos()
        self._save_all_ui_state_now()

        if _is_path_inside(normalized_dir, self._get_backup_root_dir()):
            ModernDialog.show_warning(
                self.root, "確認",
                "対象フォルダがバックアップ保存先の配下のため、検索対象から除外されます。",
            )
        self._search_snapshot = self._current_search_conditions()
        self._prev_file_list_snapshot = (
            copy.deepcopy(self.item_data),
            [(iid, self.tree.item(iid, "values"), self.tree.item(iid, "image"))
             for iid in self.tree.get_children()],
        )
        self.clear_file_list()
        self._set_running_state(True)
        self.status_msg_var.set("対象ファイルを検索しています...")
        self._schedule_wait_dialog(
            "検索中",
            "対象ファイルを検索しています...",
            on_cancel=self.stop_event.set,
        )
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
        self._worker_thread = thread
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

    def _is_excluded(
        self,
        name: str,
        full_path: str,
        exclude_patterns: list[str],
        target_dir: str = "",
    ) -> bool:
        rel_path = ""
        if target_dir:
            with contextlib.suppress(ValueError):
                rel_path = os.path.relpath(full_path, target_dir)
        for pat in exclude_patterns:
            pat_norm = pat.replace("\\", "/").strip("/")
            candidates = [name, full_path]
            if rel_path and not rel_path.startswith(".."):
                candidates.append(rel_path)
                candidates.append(rel_path.replace(os.sep, "/"))
            for cand in candidates:
                if fnmatch.fnmatch(cand, pat) or fnmatch.fnmatch(
                    cand.replace(os.sep, "/"), pat_norm
                ):
                    return True
            # docs/draft のような相対パス指定は、その配下も除外する
            if rel_path and pat_norm and "/" in pat_norm:
                rel_norm = rel_path.replace(os.sep, "/")
                if rel_norm == pat_norm or rel_norm.startswith(pat_norm + "/"):
                    return True
        return False

    @staticmethod
    def _matches_file_filter(fname: str, patterns: list[str]) -> bool:
        if not patterns:
            return True
        for pat in patterns:
            if pat in ("*", "*.*"):
                return True  # 拡張子なしファイル（README等）も対象にする
            if fnmatch.fnmatch(fname, pat):
                return True
        return False

    def _is_inside_or_same_path(self, candidate_path: str, parent_dir: str) -> bool:
        # ジャンクション／リンク別名経由でも包含判定できるよう実パスで比較する
        return _is_path_inside(candidate_path, parent_dir)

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
        skipped_files = 0
        pending_rows: list[tuple] = []
        batch_size = 200
        scanned_files = 0
        worker_error: str | None = None

        def _flush_pending_rows():
            if not pending_rows:
                return
            chunk = list(pending_rows)
            pending_rows.clear()
            self._safe_ui_after(0, self._append_tree_rows_batch, chunk)

        try:
            def _on_walk_error(_err):
                nonlocal skipped_files
                skipped_files += 1

            for root_path, dirs, files in os.walk(
                target_dir, followlinks=False, onerror=_on_walk_error
            ):
                if stop_ev.is_set():
                    break
                if not include_sub:
                    dirs.clear()
                else:
                    kept_dirs = []
                    for dname in dirs:
                        d_full = os.path.join(root_path, dname)
                        # バックアップフォルダ自体だけを剪定し、祖先フォルダは残す
                        if self._is_inside_or_same_path(d_full, backup_root_abs):
                            continue
                        if excludes and self._is_excluded(
                            dname, d_full, excludes, target_dir
                        ):
                            continue
                        kept_dirs.append(dname)
                    dirs[:] = kept_dirs

                for fname in files:
                    if stop_ev.is_set():
                        break
                    scanned_files += 1
                    if scanned_files % 500 == 0:
                        msg = f"検索中...（{scanned_files} ファイル確認 / 一致 {found_files} 件）"
                        self._safe_ui_after(0, self.status_msg_var.set, msg)
                        label = getattr(self, "_active_wait_label", None)
                        if label is not None:
                            self._safe_ui_after(0, label.set, msg)
                    full_path = os.path.join(root_path, fname)
                    if self._is_inside_or_same_path(full_path, backup_root_abs):
                        continue
                    if excludes and self._is_excluded(
                        fname, full_path, excludes, target_dir
                    ):
                        continue
                    if not self._matches_file_filter(fname, patterns):
                        continue

                    content, detected_enc = self._read_file_with_encoding(full_path, enc_option)
                    if content is None or detected_enc is None:
                        skipped_files += 1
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
            0,
            self._finish_search,
            found_files,
            total_hits,
            stop_ev.is_set(),
            worker_error,
            skipped_files,
        )

    def _append_tree_rows_batch(self, rows: list[tuple]):
        self._bulk_appending = True
        try:
            for row_args in rows:
                self._append_tree_row(*row_args)
        finally:
            self._bulk_appending = False
        self._update_count_status()
        self._refresh_tree_scrollbars()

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
        # 同一ファイルの重複行を作らない（索引でO(1)判定。大量結果でも固まらない）
        new_key = os.path.normcase(os.path.abspath(full_path))
        existing_id = self._item_path_index.get(new_key)
        if existing_id is not None and existing_id in self.item_data:
            existing_info = self.item_data[existing_id]
            vals = list(self.tree.item(existing_id, "values"))
            if len(vals) >= 6:
                vals[3] = hit_count
                vals[4] = enc
                vals[5] = nl_label
                self.tree.item(existing_id, values=vals)
            existing_info["hit_count"] = hit_count
            existing_info["encoding"] = enc
            if file_meta:
                existing_info["file_meta"] = file_meta
            return existing_id
        row_idx = len(self.item_data)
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
        self._item_path_index[new_key] = item_id
        if not self._bulk_appending:
            self._update_count_status()
            self._safe_ui_after(10, self._refresh_tree_scrollbars)
        return item_id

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
        skipped_files: int = 0,
    ):
        self._close_active_wait()
        self._set_running_state(False)
        self._update_count_status()
        self._safe_ui_after(0, self._update_column_dividers)

        if worker_error or stopped:
            _snap = getattr(self, "_prev_file_list_snapshot", None)
            if _snap and _snap[0]:
                self.clear_file_list()
                self.item_data = copy.deepcopy(_snap[0])
                for _iid, _vals, _img in _snap[1]:
                    try:
                        self.tree.insert("", tk.END, iid=_iid, values=_vals, image=_img)
                    except tk.TclError:
                        pass
                self._item_path_index = {
                    os.path.normcase(os.path.abspath(v.get("full_path", ""))): k
                    for k, v in self.item_data.items() if v.get("full_path")
                }
                self._update_count_status()
        if worker_error:
            self.status_msg_var.set(f"検索中にエラーが発生しました: {worker_error}")
            ModernDialog.show_error(
                self.root,
                "検索エラー",
                f"検索処理中に予期しないエラーが発生しました。\n\n{worker_error}",
            )
            return

        if stopped:
            self.status_msg_var.set(
                f"検索を中断しました（抽出: {found_files}ファイル / 合計 {total_hits} 箇所）"
            )
            return

        skipped_note = (
            f" / 読めずにスキップ {skipped_files} 件" if skipped_files else ""
        )
        if found_files == 0:
            self.clear_file_list()
            self.status_msg_var.set(
                f"条件に一致するファイルはありませんでした{skipped_note}"
            )
            return

        _pend = getattr(self, "_pending_search_history", None)
        if _pend:
            self._add_history("dir", _pend[0])
            self._add_history("filter", _pend[1])
            self._add_history("exclude", _pend[2])
            self._add_history("before_text_hist", _pend[3], strip_ws=False)
            self._pending_search_history = None
            self._load_history_to_combos()
        self.status_msg_var.set(
            f"検索完了: {found_files} ファイル（合計 {total_hits} 箇所）{skipped_note}"
        )
        self._safe_ui_after(20, self._refresh_tree_scrollbars)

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

    def start_replace(self, _from_preview: bool = False):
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

        search_str = self.before_text.get("1.0", "end-1c")
        replace_str = self.after_text.get("1.0", "end-1c")
        if not search_str:
            ModernDialog.show_warning(self.root, "確認", "「検索するテキスト」を入力してください。")
            return
        compiled_pat, reg_err = self._prepare_search_matcher(search_str)
        if reg_err:
            ModernDialog.show_error(self.root, "正規表現エラー", reg_err)
            return
        if not self._confirm_stale_search():
            self.status_msg_var.set("検索条件が変更されているため置換を中止しました。再検索してください")
            return

        changed_files = (
            [] if getattr(self, "_sequential_rules_active", False)
            else self._collect_externally_modified_targets(targets)
        )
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
                kind="warning",
                confirm_text="このまま続行",
                cancel_text="一旦中止",
                variant="primary",
            ):
                return

        if (
            self.entity_convert_enabled and replace_str
            and not getattr(self, "_sequential_rules_active", False)
            and find_machine_dependent_chars(replace_str)
        ):
            converted_replace = self._maybe_convert_dependent_entities(
                replace_str, "置き換えるテキスト"
            )
            if converted_replace != replace_str:
                replace_str = converted_replace
                self._replace_text_widget_content(self.after_text, replace_str)

        incompat = [] if getattr(self, "_sequential_rules_active", False) else self._find_incompatible_encoding_chars(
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

        if self.preview_before_replace and not _from_preview:
            # プレビュー自体が実行確認を兼ねるため、実行確認ダイアログは出さない
            self.open_replace_preview_dialog(proceed_to_replace=True, allow_replace_action=True)
            return

        if self.confirm_replace and not _from_preview:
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

        self._execute_replace_worker(targets, search_str, replace_str, compiled_pat=compiled_pat)

    # 置換ワーカー: 読み込み前後で stat（更新日時・サイズ・inode）を
    # 照合し、外部で変更されていたファイルは上書きせずスキップする
    # （TOCTOU対策）。シンボリックリンクはリンク先実パスへ書いて
    # リンク自体を保持する。1ファイルの失敗で全体を止めず、
    # バックアップ記録は実書き込み成功後にだけ追加する。
    def _execute_replace_worker(
        self,
        targets: list[tuple[str, dict]],
        search_str: str,
        replace_str: str,
        compiled_pat: re.Pattern | None = None,
    ):
        if self.is_running:
            return
        # 同一ファイルの重複行による二重置換・バックアップ上書きを防ぐ
        seen_paths: set[str] = set()
        deduped_targets: list[tuple[str, dict]] = []
        for item_id, info in targets:
            path_key = os.path.normcase(
                os.path.realpath(os.path.abspath(info.get("full_path", "")))
            )
            if path_key in seen_paths:
                continue
            seen_paths.add(path_key)
            deduped_targets.append((item_id, info))
        targets = deduped_targets
        if compiled_pat is None:
            pat_chk, reg_err = self._prepare_search_matcher(search_str)
            if reg_err:
                ModernDialog.show_error(self.root, "正規表現エラー", reg_err)
                return
            compiled_pat = pat_chk

        eff_mtime, eff_ctime, eff_atime = self._get_effective_date_flags()
        self._pending_replace_history = (search_str, replace_str)
        self._save_all_ui_state_now()

        self._set_running_state(True)
        self.status_msg_var.set("一括置換を実行しています...")
        self._schedule_wait_dialog(
            "一括置換を実行中",
            f"{len(targets)} 件のファイルを置換しています...",
            on_cancel=self.stop_event.set,
        )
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
        self._worker_thread = thread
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
        backed_up_records_by_root: dict[str, list[dict]] = {}
        pending_backup_record: tuple[str, dict] | None = None
        backup_failures: list[tuple[str, str]] = []
        worker_error: str | None = None

        enc_option = worker_cfg["enc_option"]
        newline_choice = worker_cfg["newline_choice"]
        eff_mtime = worker_cfg["eff_mtime"]
        eff_ctime = worker_cfg["eff_ctime"]
        eff_atime = worker_cfg["eff_atime"]
        backup_enabled = worker_cfg["backup_enabled"]
        current_bk_root = worker_cfg["backup_root_init"]

        def _stat_signature(path: str):
            try:
                st = os.stat(path)
                return (st.st_mtime_ns, st.st_size, getattr(st, "st_ino", 0))
            except OSError:
                return None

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
                # シンボリックリンクはリンク自体を実ファイル化せず、リンク先を更新する
                write_path = (
                    os.path.realpath(full_path) if os.path.islink(full_path) else full_path
                )
                sig_before_read = _stat_signature(write_path)

                content, used_enc = self._read_file_with_encoding(full_path, enc_option)
                if content is None or used_enc is None:
                    error_files += 1
                    self._safe_ui_after(0, self._mark_row_error, item_id)
                else:
                    original_nl = self._detect_original_newline(content)
                    norm_content = content.replace("\r\n", "\n").replace("\r", "\n")
                    count, replaced_norm, rep_err = count_and_replace_text(
                        norm_content=norm_content,
                        search_str=norm_search,
                        replace_str=norm_replace,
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
                        elif _stat_signature(write_path) != sig_before_read:
                            # 読み込み後に外部で変更された内容を上書きしない
                            error_files += 1
                            self._safe_ui_after(0, self._mark_row_error, item_id)
                        else:
                            new_nl_label = self._newline_label(
                                self._detect_original_newline(final_content)
                            )
                            try:
                                snapshot = (
                                    capture_file_dates(write_path)
                                    if (eff_mtime or eff_ctime or eff_atime)
                                    else None
                                )
                                rel_path = self._compute_backup_relative_path(
                                    full_path, base_root=search_root_snapshot
                                )
                                if backup_enabled:
                                    bk_ok, bk_err = self._create_backup_file_worker(
                                        full_path,
                                        run_folder_name,
                                        current_bk_root,
                                        base_root=search_root_snapshot,
                                    )
                                    if not bk_ok:
                                        fallback_bk = get_user_backup_dir()
                                        if os.path.normcase(
                                            os.path.abspath(current_bk_root)
                                        ) != os.path.normcase(
                                            os.path.abspath(fallback_bk)
                                        ) and is_dir_writable(
                                            fallback_bk, create_if_missing=True
                                        ):
                                            fb_ok, fb_err = self._create_backup_file_worker(
                                                full_path,
                                                run_folder_name,
                                                fallback_bk,
                                                base_root=search_root_snapshot,
                                            )
                                            if fb_ok:
                                                self._backup_fallback_root = fallback_bk
                                                current_bk_root = fallback_bk
                                                bk_ok = True
                                                bk_err = None
                                            else:
                                                bk_err = fb_err or bk_err

                                    if bk_ok:
                                        active_backup_root = current_bk_root
                                        did_backup = True
                                        pending_backup_record = (
                                            current_bk_root,
                                            {
                                                "rel_path": rel_path,
                                                "full_path": full_path,
                                                "count": count,
                                            },
                                        )
                                    else:
                                        err_detail = bk_err or "バックアップ保存に失敗しました"
                                        backup_failures.append((full_path, err_detail))
                                        error_files += 1
                                        self._safe_ui_after(0, self._mark_row_error, item_id)
                                        continue

                                target_dir_of_file = os.path.dirname(
                                    os.path.abspath(write_path)
                                )
                                tmp_write_path: str | None = None
                                try:
                                    with tempfile.NamedTemporaryFile(
                                        mode="w",
                                        encoding=used_enc,
                                        newline="",
                                        dir=target_dir_of_file,
                                        prefix=".mtr_tmp_",
                                        delete=False,
                                    ) as tf:
                                        tmp_write_path = tf.name
                                        tf.write(final_content)
                                        tf.flush()
                                        os.fsync(tf.fileno())
                                    with contextlib.suppress(OSError):
                                        shutil.copymode(write_path, tmp_write_path)
                                    if _stat_signature(write_path) != sig_before_read:
                                        raise OSError(
                                            "置換直前にファイルが外部で変更されたためスキップしました"
                                        )
                                    os.replace(tmp_write_path, write_path)
                                    tmp_write_path = None
                                finally:
                                    if tmp_write_path and os.path.exists(tmp_write_path):
                                        with contextlib.suppress(OSError):
                                            os.remove(tmp_write_path)

                                if snapshot is not None:
                                    with contextlib.suppress(OSError):
                                        restore_file_dates(
                                            write_path,
                                            snapshot,
                                            preserve_mtime=eff_mtime,
                                            preserve_ctime=eff_ctime,
                                            preserve_atime=eff_atime,
                                        )

                                replaced_files += 1
                                total_replaced_count += count
                                if pending_backup_record is not None:
                                    bk_root_done, rec_done = pending_backup_record
                                    pending_backup_record = None
                                    root_records = backed_up_records_by_root.setdefault(
                                        bk_root_done, []
                                    )
                                    root_records.append(rec_done)
                                    # 途中で落ちても復元できるよう逐次メタデータを書く
                                    if len(root_records) <= 200 or len(root_records) % 20 == 0:
                                        self._write_backup_metadata(
                                            run_folder_name=run_folder_name,
                                            search_root=search_root_snapshot,
                                            search_str=norm_search,
                                            replace_str=norm_replace,
                                            backed_up_records=list(root_records),
                                            stopped=False,
                                            backup_root_override=bk_root_done,
                                            filter_text=worker_cfg["filter_text"],
                                            exclude_text=worker_cfg["exclude_text"],
                                            encoding_text=enc_option,
                                            newline_text=newline_choice,
                                            date_summary=worker_cfg["date_summary"],
                                            eff_m=eff_mtime,
                                            eff_c=eff_ctime,
                                            eff_a=eff_atime,
                                        )
                                self._safe_ui_after(
                                    0,
                                    self._mark_row_replaced,
                                    item_id,
                                    count,
                                    used_enc,
                                    new_nl_label,
                                )
                            except (OSError, UnicodeError):
                                error_files += 1
                                self._safe_ui_after(0, self._mark_row_error, item_id)

                if processed_files % 10 == 0 or processed_files == total_targets:
                    _publish_replace_progress()
        except Exception as exc:
            worker_error = f"{type(exc).__name__}: {exc}"

        if did_backup:
            for bk_root_done, root_records in backed_up_records_by_root.items():
                self._write_backup_metadata(
                    run_folder_name=run_folder_name,
                    search_root=search_root_snapshot,
                    search_str=norm_search,
                    replace_str=norm_replace,
                    backed_up_records=root_records,
                    stopped=stop_ev.is_set(),
                    backup_root_override=bk_root_done,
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
                    bk_root_done, max_gens=worker_cfg["backup_max_gens"]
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
            backup_failures,
        )

    def _mark_row_replaced(self, item_id: str, count: int, used_enc: str, nl_label: str):
        if item_id in self.item_data:
            vals = list(self.tree.item(item_id, "values"))
            vals[0] = "置換済"
            vals[3] = count
            vals[4] = used_enc
            vals[5] = nl_label
            self.tree.item(item_id, values=vals)
            # 置換済み行はチェックを外して二重実行を防ぐ
            self.item_data[item_id]["checked"] = False
            self.tree.item(item_id, image=self.img_unchecked)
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
            removed = self.item_data.pop(item_id, None)
            if removed:
                self._item_path_index.pop(
                    os.path.normcase(os.path.abspath(removed.get("full_path", ""))),
                    None,
                )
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
        backup_failures: list[tuple[str, str]] | None = None,
    ):
        self._close_active_wait()
        self._set_running_state(False)

        if backup_failures:
            sample_lines = "\n".join(
                f"・{os.path.basename(p)}: {err}" for p, err in backup_failures[:5]
            )
            more_cnt = len(backup_failures) - 5
            more_txt = f"\n（ほか {more_cnt} 件）" if more_cnt > 0 else ""
            ModernDialog.show_warning(
                self.root,
                "バックアップ作成エラー",
                f"{len(backup_failures)} 件のファイルでバックアップ保存に失敗したため、\n"
                f"データ保護のため該当ファイルの置換をスキップしました。\n\n"
                f"{sample_lines}{more_txt}",
            )

        if not worker_error and not stopped:
            _pend = getattr(self, "_pending_replace_history", None)
            if _pend:
                self._add_history("before_text_hist", _pend[0], strip_ws=False)
                self._add_history("after_text_hist", _pend[1], strip_ws=False)
                self._pending_replace_history = None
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
                f"置換を中断しました（完了 {replaced_files} 件 / 合計 {total_replaced_count} 箇所 / 未書き込み {skipped_zero_files} 件）"
            )
        else:
            _fb = getattr(self, "_backup_fallback_root", "")
            self._backup_fallback_root = ""
            _fb_note = f"（バックアップは {_fb} へ退避保存）" if _fb else ""
            self.status_msg_var.set(
                f"置換が完了しました（{replaced_files}ファイル更新 / {skipped_zero_files}ファイル未書き込み）{_fb_note}"
            )

_SINGLE_INSTANCE_MUTEX = None


def _acquire_single_instance() -> bool:
    """Windowsミューテックスで単一起動に制限する。既存があればFalse。"""
    global _SINGLE_INSTANCE_MUTEX
    if os.name != "nt":
        return True
    try:
        kernel32 = ctypes.windll.kernel32
        handle = kernel32.CreateMutexW(None, False, "MultiTextReplacer_SingleInstance")
        if not handle:
            return True
        _SINGLE_INSTANCE_MUTEX = handle
        if kernel32.GetLastError() == 183:  # ERROR_ALREADY_EXISTS
            ctypes.windll.user32.MessageBoxW(
                None,
                "MultiTextReplacer は既に起動しています。",
                "MultiTextReplacer",
                0x40,
            )
            return False
    except Exception:
        return True
    return True


if __name__ == "__main__":
    if not _acquire_single_instance():
        raise SystemExit(0)
    enable_high_dpi_and_modern_window()
    main_root = tk.Tk()
    # アイコン設定前に既定の羽アイコンが見えないよう、初期化完了まで隠す
    main_root.withdraw()
    app = MultiTextReplacerApp(main_root)
    main_root.deiconify()
    main_root.mainloop()
