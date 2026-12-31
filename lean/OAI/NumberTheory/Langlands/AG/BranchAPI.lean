module

public import OAI.NumberTheory.Langlands.AG.Branch.Defs
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-! # Splitting finite unramified maps: API -/

@[expose] public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y : Space k}

/-- Split into finitely many closed branches. -/
def BranchSplit (f : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (s : ι → Set X.Pt),
    (∀ x, ∃! i, x ∈ s i) ∧ (∀ i, IsClopen (s i)) ∧
      ∀ i, ClosedImm ((X.onSet (s i)).ι ≫ f)

variable (k) in
/-- The splitting and affine lifting theorems. -/
class BranchAPI : Prop where
  affine_lift {X : Space k} {A : CommAlgCat.{0} k} {f : X ⟶ Spec A}
    (h : Branch f) : ∃ (B : CommAlgCat.{0} k) (i : X ⟶ Spec B) (p : Spec B ⟶ Spec A),
      i ≫ p = f ∧ ClosedImm i ∧ Etale p
  split {X : Space k} {A : CommAlgCat.{0} k} {f : X ⟶ Spec A}
    (h : Branch f) : ∃ (B : CommAlgCat.{0} k) (p : Spec B ⟶ Spec A),
      Etale p ∧ Function.Surjective (ptMap p) ∧ BranchSplit (pb.snd f p)

namespace Branch
export BranchAPI (affine_lift split)
end Branch
end OAI.NumberTheory.Langlands.AG
