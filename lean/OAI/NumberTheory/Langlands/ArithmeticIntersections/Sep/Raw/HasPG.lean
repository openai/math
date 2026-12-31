module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.PG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Raw

/-!
# Product subgradient property for raw volumes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

/-- Subgradient property for score increments based on color tallies. -/
def Raw.HasPG {F : Type} [Field F] (u : Raw F) : Prop :=
  ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X : Tri F R B C}, X.Sound →
  ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (χ : I → C → ℝ), (∀ i c, χ i c = 0 ∨ χ i c = 1) →
  PGMulti (Fintype.card J) (fun g : I → ℝ → ℝ =>
    u.val ((X.pow J).bump (fun c => ∑ i, g i (∑ j, χ i (c j)))) -
      Fintype.card J * u.val X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
