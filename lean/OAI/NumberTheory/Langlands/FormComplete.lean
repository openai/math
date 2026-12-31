module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole

/-!
A valid base has complete form metric (by EC).
-/

public section

namespace OAI.NumberTheory.Langlands

class BaseFormCompleteAPI : Prop where
  formComplete (B : Base) [B.Valid] : B.R.FormComplete

theorem Base.formComplete (B : Base) [B.Valid] [BaseFormCompleteAPI] :
    B.R.FormComplete :=
  BaseFormCompleteAPI.formComplete B

end OAI.NumberTheory.Langlands
