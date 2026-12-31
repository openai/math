module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Torsion sizes

As used e.g. in Paper 2 `fc:orb:lex`, `fc:O15:size`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

/-- An additive size on torsion objects scaling under tensoring by a bundle.
Only values on torsion objects matter. -/
structure IsTorsionSize (l : R.C → ℝ) : Prop where
  nonneg (X) [IsTorsion X] : 0 ≤ l X
  add {X Y Z} {f : Mor X Y} {g : Mor Y Z} [IsTorsion Y] :
    ShortExactA f g → l Y = l X + l Z
  tensor (A : R.Bundle) (X) [IsTorsion X] :
    l (A.obj ⊗ₒ X) = A.rank * l X

/-- Torsion size dominated by degree. -/
structure IsBoundedSize (l : R.C → ℝ) : Prop extends IsTorsionSize l where
  le_deg (X) [IsTorsion X] : l X ≤ R.deg X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
