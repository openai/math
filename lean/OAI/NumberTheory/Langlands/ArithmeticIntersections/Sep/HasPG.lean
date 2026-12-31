module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawX
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Raw.HasPG

/-!
# Multisite raw subgradient
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor

/-- Subgradient property for score increments based on color tallies. -/
def RawX.HasPG {F S : Type} [Field F] (u : RawX F S) : Prop :=
  ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] (D : Format S B)
    {X : Tri F R B C}, X.Sound →
  ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
    (χ : I → C → ℝ), (∀ i c, χ i c = 0 ∨ χ i c = 1) →
  PGMulti (Fintype.card J) (fun g : I → ℝ → ℝ =>
    u.val (.pi fun _ => D) ((X.pow J).bump (fun c => ∑ i, g i (∑ j, χ i (c j)))) -
      Fintype.card J * u.val D X)

lemma Raw.HasPG.unplaced {F S : Type} [Field F] {u : Raw F} (h : u.HasPG) :
    (u.unplaced (S := S)).HasPG :=
  fun _ _ s => h s

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
