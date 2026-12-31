module

public import OAI.NumberTheory.Langlands.Jensen.MarkW
public import OAI.NumberTheory.Langlands.Cyc.Sample
public import OAI.NumberTheory.Langlands.Cyc.Action

/-!
# Regular families of lattices on the cyclotomic disk

The mixer records the other motions (on possibly smaller open sets)
that we want our families to move jointly with. We require all rotations in
this jointness, and uniform continuity after division by depth in a sense
suited to high-point comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open Cyc Jensen

structure Mixer (p : ℕ) [Fact p.Prime] (C : Ac.{0})
    [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}] where
  watch (U : Set (BLine (K p))) (g : Rack.Gens (FB.system C) (K p)) : Prop

namespace Mixer

variable {p : ℕ} [Fact p.Prime] {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {A : FB C} (M : Mixer p C)

structure Valid : Prop where
  some_watch : ∃ g, M.watch (punct p) g
  on {U g} : M.watch U g → On (FB.system C) U g
  domain {U g} : M.watch U g → IsOpen U ∧ U ⊆ punct p

/-- Growth bounded by depth (in both signs). -/
def Modest (x : K p → BL A) : Prop :=
  ∃ t : ℝ, ∀ z, Good z →
    (BL.base _).move (-(t * v z)) ≤ x z ∧ x z ≤ (BL.base _).move (t * v z)

/-- Approximate agreement at bounded relative precision. -/
def Tuneful (x : K p → BL A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t > (1 : ℝ), ∀ z, Good z →
    ∀ y, Near (t * v z) y z →
      rdist (x y) (x z) ≤ ε * v z

/-- Regularity condition: joint marking (even after rotation),
growth, and approximate agreement. -/
structure Mood (x : K p → BL A) : Prop where
  mark {U g} : M.watch U g → ∀ a : ℤ_[p]ˣ, MarkBL U g (x ∘ pow a)
  modest : Modest x
  tuneful : Tuneful x

end Mixer
end OAI.NumberTheory.Langlands.ArithmeticShtukas
