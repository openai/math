module

public import OAI.NumberTheory.Langlands.LayoutSplit
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Layouts up to small defect

In a sequence with bounded lengths, vanishing defect means equality or isomorphism
after passing to length limits. We keep finite-stage bounds, both for quantitative
results and to work with layouts indexed on varying sets without list categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z : C} {ι κ : Type*}

namespace RelA

variable (ℓ : Length C ℝ)

/-- Lattice distance of graphs. -/
def dist₁ (R S : RelA X Y) : ℝ := ℓ.sbDist R.sb S.sb

/-- Length of the image modulo multiple values, equivalently domain modulo kernel. -/
def rank (R : RelA X Y) : ℝ := ℓ.sb R.range - ℓ.sb R.mulVal

/-- Cost of composing through this relation as if it were an isomorphism. -/
def defect (R : RelA X Y) : ℝ := ℓ X + ℓ Y - 2 * R.rank ℓ

end RelA

namespace Layout

variable (ℓ : Length C ℝ)

/-- Failure to be an exact decomposition. -/
def defect (L : Layout X ι) : ℝ := L.pack.defect ℓ

/-- Layouts agree up to a budget. Inexact comparison is by a low-defect,
exactly blockwise relation; the packs are allowed extra disagreement in `X`. -/
def Aligns (L L' : Layout X ι) (ε : ℝ) : Prop :=
  ∃ R : RelA L.obj L'.obj, R.Blockwise L.split L'.split ∧
    R.defect ℓ ≤ ε ∧
    L.pack.dist₁ ℓ (R ≫ᵣ L'.pack) ≤ ε ∧
    L'.pack.dist₁ ℓ (R.flip ≫ᵣ L.pack) ≤ ε

/-- Refinement up to a budget means agreement after grouping. -/
def Refines (L : Layout X ι) (L' : Layout X κ) (f : ι → κ) (ε : ℝ) : Prop :=
  (L.map f).Aligns ℓ L' ε

end Layout

end OAI.NumberTheory.Langlands
