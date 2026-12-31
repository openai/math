module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Arithmetic degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [Coherent R] (A : R.Bundle)

/-- The degree functional on cuts. -/
def degree : Degree A.Cut where
  toFun := A.d
  bot := A.d_bot
  top_ne_bot := ((EReal.bot_lt_coe _).trans_le A.deg_le_d_top).ne'
  bounded := Coherent.bounded A
  supermod := A.d_add_d_le
  usc := Coherent.usc A

@[simp] theorem degree_apply (X : A.Cut) : A.degree X = A.d X := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
