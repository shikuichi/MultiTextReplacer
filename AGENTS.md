# AGENTS.md

このファイルは、AIコーディングエージェント（GitHub Copilot, Claude Code, Cursor 等）が `MultiTextReplacer` リポジトリで作業する際のプロジェクト仕様・設計方針・開発ルールを定義します。

## プロジェクト概要

- **アプリケーション名**: MultiTextReplacer（複数行テキスト一括置換）
- **作者 / 運営**: しくいち（しくいちの散歩道 / https://491mhz.net/tools/MultiTextReplacer/）
- **リポジトリ**: https://github.com/shikuichi/MultiTextReplacer
- **ライセンス**: GNU General Public License v3 (GPLv3)
- **対応環境**: Windows 10 / Windows 11 (64-bit) / Python 3.10 以上
- **依存関係**: **Python 標準ライブラリのみ**（外部サードパーティ製パッケージへの依存を追加しないこと）
- **ランタイムと配布要件**: 配布用 `.exe` の実行環境では「Microsoft Visual C++ v14 再頒布可能パッケージ（x64）」が必要になる場合がある。  Nuitka ビルド時の `Cannot find Windows Runtime DLLs` 警告は開発機環境では問題になりにくいが、配布先環境で起動時エラーが出る場合は同パッケージの案内・導入を行うこと。`--include-data-files` によるシステム DLL の手動同梱はパス衝突等のリスクがあるため行わないこと。

## 主要ファイル構成

- `MultiTextReplacer.py`: アプリケーション本体（UI描画・検索/置換ワーカー・正規表現エンジン・設定保存・バックアップ・レクチャーモードを内包）
- `USAGE.md`: ユーザー向け操作ガイド・補足説明
- `README.md`: リポジトリ概要
- `examples/syntax_specs.example.json`: 外部シンタックスハイライト定義のサンプルJSON
- `app.ico`: Windows実行ファイルおよびウィンドウタイトルバー用アイコン

## アーキテクチャと設計上の重要ポイント

### 1. ゼロ依存のカスタムUI（Tkinterベース）
- 標準の `tkinter` / `ttk` と `ctypes` のみでモダンな角丸UIを構築している。
- `AntiAliasedCornerCache`: 8×8（64サブピクセル）のスーパーサンプリングで角丸パーツの `tk.PhotoImage` を生成・キャッシュする。新しいカスタムウィジェットを追加する際はこの描画基盤を利用すること。
- `ModernScrollbar` / `RoundedCard` / `RoundedField` / `RoundedButton` / `ModernCheckbutton` / `ModernPopupMenu` / `ModernMenuBar` / `ModernSelectBox` / `ModernComboInput` / `ModernDialog`: 標準ダイアログ（`tkinter.messagebox`）ではなく `ModernDialog` を使用すること。
- Windows固有API（`ctypes`）:
  - 高DPIスケーリング（`SetProcessDpiAwarenessContext` による PerMonitorV2 優先適用、および `SetProcessDpiAwareness` へのフォールバック）と、モーダル選択ダイアログでの `WS_SYSMENU` 非表示／`Alt+F4` 抑止
  - DWMタイトルバー配色変更（`DwmSetWindowAttribute`）
  - エクスプローラーからのドラッグ＆ドロップ（`WM_DROPFILES` サブクラス化フック＋`PyGILState_Ensure` によるスレッド安全なキュー処理）
  - Windowsファイル作成日時（`ctime`）復元（`CreateFileW` + `SetFileTime`）

### 2. 設定ストレージと書き込み保護領域への対応
- 初回起動時はユーザー同意（`storage_consent_granted`）を得たうえで設定ファイルを作成する。「作成しない」選択時はメモリ上のみで動作する。
- 保存形式は **SQLite（`.db` / WALモード）** を既定とし、設定画面から **JSON（`.json`）** および任意保存先への切り替え・データ移行が可能。
- 保存先パスは `%LOCALAPPDATA%\MultiTextReplacer\setting\storage_location.db`（ロケーターDB）で管理する。
- `C:\Program Files\` 等の書き込み制限領域（`is_restricted_write_location`）に配置された場合は、自動的に `%LOCALAPPDATA%\MultiTextReplacer` 配下へ保存先を切り替える。
- テンポラリディレクトリ（`TEMP` / `TMP` / `tempfile.gettempdir()`）配下のパスは設定や履歴に永続化しない（`is_temp_path` で除外）。
- プログラム直下とユーザーフォルダの両方に設定ファイルが存在する場合は、縦横スクロールバー付き選択ダイアログでどちらを読み込むかユーザーに確定させる。
- `.json` 設定ファイルがある場合や `.db` から `.json` へ移行した場合は、実パス基準で旧 `.db`（および `-wal` / `-shm`）の削除・退避・保持を確認し、使用中ロック等で削除できない場合も GC＋リトライ後に安全に案内して続行する。

### 3. 正規表現検索・置換エンジン（v1.3.0.0〜）
- `compile_search_regex` / `count_and_replace_text` / `_unescape_replacement_text` により、オン/オフ切替、適用モード（`search_only` / `replace_only` / `both`）、フラグ指定（`MULTILINE` / `DOTALL` / `IGNORECASE`）、構文・展開エラー検出を提供する。
- 設定キーは `regex_enabled` / `regex_mode` / `regex_multiline` / `regex_dotall` / `regex_ignorecase` で永続化する。

### 4. 機種依存文字・絵文字/特殊文字の検出と実体参照変換（v1.4.0.0〜）
- 囲み文字・丸数字・ローマ数字・CJK互換漢字・異体字・非CP932文字を対象に、D&D・テキスト貼り付け（`<<Paste>>`）・一括置換実行時の確認付き数値文字実体参照（`&#数値;`）変換をサポートする。
- ZWJ、異体字選択子、肌色修飾子、拡張絵文字ブロックを含む絵文字・特殊文字の検出とグラフィカル強調表示を行う。

### 5. バックアップとレクチャーモードの安全性
- 置換実行前のバックアップは `mtr_bk_*` フォルダ配下に相対パスを維持して保存し、`backup_info.txt` と `backup_manifest.json` を生成する。
- レクチャーモード終了時（`_cleanup_demo_backup_data` / `_cleanup_demo_temp_dir`）は、追跡対象やデモ関連バックアップフォルダを片付けて練習データを残さないようにする。

### 6. スレッド・UI安全性
- ファイル検索・一括置換の重い処理は `threading.Thread(..., daemon=True)` と `self.stop_event` で非同期実行し、UI更新は `self._safe_ui_after()` 経由でメインスレッドに委譲する。

## コーディング・更新ルール（厳守事項）

1. **バージョニング規則（4桁表記: `メジャー.マイナー.ビルド.リビジョン`）**
   - 軽微な修正・微調整: 4桁目を `+1`（例: `1.4.0.0` → `1.4.0.1`）
   - まとまったバグ修正・小改善: 3桁目を `+1`、4桁目を `0` に戻す（例: `1.4.1.0`）
   - 機能追加: 2桁目を `+1`、3・4桁目を `0` に戻す（例: `1.5.0.0`）
   - 大規模な仕様変更・刷新: 1桁目を `+1`、下位桁をすべて `0` に戻す（例: `2.0.0.0`）
   - コード先頭コメントおよび `show_about_dialog()` 内のバージョン表記を更新し、コメントアウト内に変更理由と日付（`YYYY-MM-DD`）を1行で記載する。

2. **文字コード・改行・機種依存文字の扱い**
   - Pythonソースファイルおよびドキュメントは `UTF-8` で保存する。
   - HTMLや出力テキストに関わる処理で機種依存文字を扱う際は、自動変換せずユーザー確認付きで数値文字実体参照（`&#数値;`）へ変換する既存仕様（`_maybe_convert_dependent_entities`）を維持する。

3. **外部プロセス実行のセキュリティ**
   - 外部エディタ起動時は必ず `subprocess.Popen(cmd, shell=False)` を使用し、`shell=True` は使用しないこと。

4. **クレジット・ライセンス表記の保持**
   - GPLv3ライセンス表記、および「GrepReplace」（株式会社ドリームハイブ様）への謝辞・非公式オマージュである旨の表記（`show_about_dialog()` 内）を削除・改変しないこと。
