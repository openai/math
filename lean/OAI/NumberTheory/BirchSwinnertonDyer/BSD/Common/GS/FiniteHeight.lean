module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

/-- Condition on the special fiber. -/
def GS.FiniteHeight {k : Type} [Field k] (Y : GS k) : Prop :=
  ∀ n : ℕ, 0 < n →
    IsFinite (n • 𝟙 Y).scheme.left ∧
    Flat (n • 𝟙 Y).scheme.left ∧
    Surjective (n • 𝟙 Y).scheme.left

theorem GS.FiniteHeight.bc {k l : Type} [Field k] [Field l]
    {Y : GS k} (hy : Y.FiniteHeight) (f : k →+* l) : (Y.bc f).FiniteHeight := by
  intro n hn
  have h : n • 𝟙 (Y.bc f) = (n • 𝟙 Y).bc f := rfl
  rw [h]
  exact ⟨prop_bc _ _ (hy n hn).1 f, prop_bc _ _ (hy n hn).2.1 f, prop_bc _ _ (hy n hn).2.2 f⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
