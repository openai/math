module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-! Notation for specialization with spectator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place}

/-- Specialization on a pair of bundles, transported through associativity so it lives
in a product with the second factor reduced and the first factor free. -/
def spTensor (s : Specialization v) (a b : ℝ) (A B : R.Bundle) (X : (A.tensor B).Cut) :
    Sb (A.obj ⊗ₒ v.reduce a b B.obj) :=
  (tAssoc A.obj B.obj (v.window a b)).hom.push (s.sp a b _ X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
