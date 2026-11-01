theory M_Lexer
  imports Main
begin

datatype token =
    TokIf
  | TokElse
  | TokFor
  | TokVar
  | TokFun
  | TokIdent string
  | TokInt nat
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

definition is_digit :: "char \<Rightarrow> bool" where
"is_digit c \<longleftrightarrow> c \<in> set ''0123456789''"

definition is_alpha :: "char \<Rightarrow> bool" where
  "is_alpha c \<longleftrightarrow> c \<in> set ''abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ''"

definition is_ident_start :: "char \<Rightarrow> bool" where
"is_ident_start c \<longleftrightarrow> is_alpha c \<or> c = CHR ''_''"

definition is_ident_char :: "char \<Rightarrow> bool" where
"is_ident_char c \<longleftrightarrow> is_ident_start c \<or> is_digit c"

definition is_escapes :: "char \<Rightarrow> bool" where
"is_escapes c \<longleftrightarrow> c \<in> {CHR '' '', CHR ''\<newline>'', char_of(9::nat), char_of(13::nat)}"

definition lookup_keyword :: "string \<Rightarrow> token" where
"lookup_keyword s = 
  (if s = ''if'' then TokIf
   else if s = ''else'' then TokElse
   else if s = ''for'' then TokFor
   else if s = ''var'' then TokVar
   else if s = ''fun'' then TokFun
   else if s = ''true'' then TokBool True
   else if s = ''false'' then TokBool False
   else TokIdent s)"

fun string_to_nat_conv :: "nat \<Rightarrow> string \<Rightarrow> nat" where
 "string_to_nat_conv acc [] = acc"
|"string_to_nat_conv acc (c # cs) = string_to_nat_conv (acc * 10 + (of_char c - of_char (CHR ''0''))) cs"

function tokenize :: "string \<Rightarrow> token list" where
 "tokenize [] = []"
|"tokenize (c # cs) = (if is_escapes c then tokenize cs
  else if c = CHR ''/'' \<and> cs \<noteq> [] \<and> hd cs = CHR ''/'' 
    then tokenize (dropWhile (\<lambda>ch. ch \<noteq> CHR ''\<newline>'') cs)
  else if c = CHR ''='' \<and> cs \<noteq> [] \<and> hd cs = CHR ''=''
    then TokEq # tokenize (tl cs)
  else if c = CHR ''!'' \<and> cs \<noteq> [] \<and> hd cs = CHR ''=''
    then TokNeq # tokenize (tl cs)
  else if c = CHR ''<'' \<and> cs \<noteq> [] \<and> hd cs = CHR ''=''
    then TokLeq # tokenize (tl cs)
  else if c = CHR ''>'' \<and> cs \<noteq> [] \<and> hd cs = CHR ''=''
    then TokGeq # tokenize (tl cs)
  else if c = CHR ''&'' \<and> cs \<noteq> [] \<and> hd cs = CHR ''&''
    then TokAnd # tokenize (tl cs)
  else if c = CHR ''|'' \<and> cs \<noteq> [] \<and> hd cs = CHR ''|''
    then TokOr # tokenize (tl cs)
  else if c = CHR ''<'' \<and> cs \<noteq> [] \<and> hd cs = CHR ''<''
    then TokShl # tokenize (tl cs)
  else if c = CHR ''>'' \<and> cs \<noteq> [] \<and> hd cs = CHR ''>''
    then TokShr # tokenize (tl cs)
  else if c = CHR ''+'' then TokPlus # tokenize cs
  else if c = CHR ''-'' then TokMinus # tokenize cs
  else if c = CHR ''*'' then TokStar # tokenize cs
  else if c = CHR ''/'' then TokSlash # tokenize cs
  else if c = CHR ''%'' then TokMod # tokenize cs
  else if c = CHR ''&'' then TokAmp # tokenize cs
  else if c = CHR ''|'' then TokPipe # tokenize cs
  else if c = CHR ''^'' then TokCaret # tokenize cs
  else if c = CHR ''!'' then TokNot # tokenize cs
  else if c = CHR ''='' then TokAssign # tokenize cs
  else if c = CHR ''<'' then TokLt # tokenize cs
  else if c = CHR ''>'' then TokGt # tokenize cs
  else if c = CHR ''('' then TokLParen # tokenize cs
  else if c = CHR '')'' then TokRParen # tokenize cs
  else if c = CHR ''{'' then TokLBrace # tokenize cs
  else if c = CHR ''}'' then TokRBrace # tokenize cs
  else if c = CHR '';'' then TokSemicolon # tokenize cs
  else if c = CHR '','' then TokComma # tokenize cs
  else if is_ident_start c
    then let rest = dropWhile is_ident_char (c # cs);
             kw_id = takeWhile is_ident_char (c # cs)
         in lookup_keyword kw_id # tokenize rest
  else if is_digit c 
    then let rest = dropWhile is_digit (c # cs);
             num_str = takeWhile is_digit (c # cs)
         in TokInt (string_to_nat_conv 0 num_str) # tokenize rest
  else [TokError (c # [])])"
  by pat_completeness auto

lemma is_ident_start_imp_char:
  "is_ident_start c \<Longrightarrow> is_ident_char c"
  by (simp add: is_ident_char_def)

termination tokenize
  by (relation "measure length") (auto simp: length_dropWhile_le less_Suc_eq_le is_ident_start_imp_char)

value "tokenize ''fun umer()elseif''"

export_code tokenize in OCaml

end