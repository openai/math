module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- The total torsion length from degree. -/
@[expose] def degLength (R : Arith) : TorsionLength R where
  toFun := R.deg
  nonneg := R.deg_nonneg
  add := fun h => R.deg_exact h
  tensor X T _ _ := by simp

variable {R : Arith}

@[simp] theorem degLength_apply (X : R.C) : R.degLength X = R.deg X := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
