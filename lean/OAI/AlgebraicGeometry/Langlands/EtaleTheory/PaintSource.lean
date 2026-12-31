module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Palette.PaletteFull

/-!
# Criterion for a palette via Pic
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

/-- Availability of a palette from a line trivial off the center. -/
def PaintSource [IntegralBC] : Prop :=
  ∀ {X Z : Spc} [IsScheme X] {ℓ : ℕ} [Fact ℓ.Prime]
    (_ : InvertibleOn X ℓ) {i : Z ⟶ X} (_ : ClosedImm i)
    (x : Pic X) (_ : ∀ {U : Spc} (j : U ⟶ X),
      Disjoint (Set.range (ptMap i)) (Set.range (ptMap j)) → Pic.pull j x = 0),
    ∃ a : Palette ℓ i, ∀ {K : Type} [Field K] [IsAlgClosed K] (v : Lyn (spec K) ⟶ X),
      (∀ y, Pic.pull v x ≠ ℓ • y) → a.Paints v

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
