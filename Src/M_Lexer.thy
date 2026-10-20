theory M_Lexer
  imports Main
begin

definition ends_with :: "string \<Rightarrow> string \<Rightarrow> bool" where
"ends_with suf s \<longleftrightarrow> (drop (length s - length suf) s = suf \<and> length s \<ge> length suf)"

definition is_corre_file_ext :: "string \<Rightarrow> bool" where
"is_corre_file_ext file_path = ends_with ''.M'' file_path"

lemma ends_with_eval_corre_file_name: "is_corre_file_ext ''main.M''"
  unfolding is_corre_file_ext_def ends_with_def
  by eval

lemma ends_with_eval_neg_file_name: "\<not> is_corre_file_ext ''main.TXT''"
  unfolding is_corre_file_ext_def ends_with_def
  by eval

lemma ends_with_suff_file_name: "\<not> is_corre_file_ext ''go''"
  unfolding is_corre_file_ext_def ends_with_def
  by eval

datatype token =
    TokIf
  | TokElse
  | TokFor
  | TokVar
  | TokIdent string
  | TokInt int
  | TokBool bool
  | TokPlus        (* + *)
  | TokMinus       (* - *)
  | TokStar        (* * *)
  | TokSlash       (* / *)
  | TokMod         (* % *)
  | TokAmp         (* & *)
  | TokPipe        (* | *)
  | TokCaret       (* ^ *)
  | TokShl         (* << *)
  | TokShr         (* >> *)
  | TokEq          (* == *)
  | TokNeq         (* != *)
  | TokLt          (* < *)
  | TokLeq         (* <= *)
  | TokGt          (* > *)
  | TokGeq         (* >= *)
  | TokAnd         (* && *)
  | TokOr          (* || *)
  | TokNot         (* ! *)
  | TokAssign      (* = *)
  | TokLParen      (* ( *)
  | TokRParen      (* ) *)
  | TokLBrace      (* { *)
  | TokRBrace      (* } *)
  | TokSemicolon   (* ; *)
  | TokComma       (* , *)
  | TokError string

end