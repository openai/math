module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.OCRealization

/-!
# Existence with prescribed coordinates

Paper 1 Theorem `exist:prescribed`. We use this interface principally through
`HaveBase` (some valid arithmetic), which has lighter imports.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- Existence of an EC separating reduced arithmetic at any prescribed scale. -/
def ExistsPrescribed : Prop :=
  ∃ D : ℝ → ℕ, ∀ s : OC.Scale, ∃ κ : Cardinal.{0}, ∀ Λ ≥ κ, Arith.LargeCard Λ →
    ∃ B : Base, B.R.Ambient ∧ B.R.EC Λ ∧ B.R.SeparatesAbove D ∧ B.Regular ∧
      Nonempty (OC.Realization s B)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
