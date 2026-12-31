module

public import OAI.NumberTheory.Langlands.AG.InvSystem.System
public import OAI.NumberTheory.Langlands.AG.QcqsScheme.Qcqs

/-! # Limits with affine transition maps -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open Space

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable {L : Space k}

/-- A limit of qcqs schemes with affine transitions. -/
structure IsAffineLimit (s : InvSystem k ι) (π : (i : ι) → L ⟶ s.obj i) : Prop
    extends s.IsLimit π where
  stage (i : ι) : QcqsScheme (s.obj i)
  transition {i j : ι} (a : i ≤ j) : Affine (s.map a)

/-- Coverage by an open subset detected on the limit. -/
def DetectOpen (s : InvSystem k ι) (π : (i : ι) → L ⟶ s.obj i) : Prop :=
  ∀ (i : ι) (U : Set (s.obj i).Pt), IsOpen U → (∀ x, ptMap (π i) x ∈ U) →
    ∃ (j : ι) (a : i ≤ j), ∀ x, ptMap (s.map a) x ∈ U

/-- Opens pulled from stages form a basis. -/
def OpenBasis (s : InvSystem k ι) (π : (i : ι) → L ⟶ s.obj i) : Prop :=
  ∀ (V : Set L.Pt), IsOpen V → ∀ x ∈ V, ∃ (i : ι) (U : Set (s.obj i).Pt),
    IsOpen U ∧ ptMap (π i) x ∈ U ∧ ptMap (π i) ⁻¹' U ⊆ V

end OAI.NumberTheory.Langlands.AG.InvSystem
