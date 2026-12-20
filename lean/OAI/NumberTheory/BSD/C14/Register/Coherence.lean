module

public import OAI.NumberTheory.BSD.C14.Register.Coherent
import OAI.NumberTheory.BSD.C14.Register.UnionLaws
import OAI.NumberTheory.BSD.C14.Register.UnionPt

/-!
# Coordinate coherence

Structural laws via the pure tensor technique. We keep pure points
based in `w.base _` for rewriting.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C14.Word
open ShaFiniteness Stage Obj
open scoped Across

variable {A : AC} [A.Tensor] (w : Word A) {S T U : Sites A}

private def bp (x : ∀ i : S, (w.cell i).fiber.TPt) : (w.base S).fiber.TPt :=
  TPt.tensor x

private theorem bp_ext {Z : A.G.Obj} {e f : Z ≅ₒ (w.base S).fiber}
    (h : ∀ x, e.symm.hom.pt (bp w x) = f.symm.hom.pt (bp w x)) :
    e = f :=
  Iso.ext_symm_tensor_pt (X := fun i : S => (w.cell i).fiber) h

private theorem merge_bp (d : Disjoint S T) (h : S ∪ T = U)
    (x : ∀ i : U, (w.cell i).fiber.TPt) :
    (w.merge d h).symm.hom.pt (bp w x) =
      bp w (fun i : S => x ⟨i, h ▸ Finset.mem_union_left _ i.property⟩) ⊗ᵖ
        bp w (fun i : T => x ⟨i, h ▸ Finset.mem_union_right _ i.property⟩) :=
  tensorUnion_symm_pt (fun i => (w.cell i).fiber) d h x

private theorem one_bp (a)
    (x : ∀ i : ({a} : Sites A), (w.cell i).fiber.TPt) :
    (w.one a).symm.hom.pt (bp w x) = x default := by
  delta one
  rw [Iso.symm_symm]
  exact tensorOne_pt (fun i : ({a} : Sites A) => (w.cell i).fiber) x

private theorem empty_bp (x : ∀ i : (∅ : Sites A), (w.cell i).fiber.TPt) :
    w.empty.symm.hom.pt (bp w x) = TPt.unit := by
  delta empty
  rw [Iso.symm_symm]
  exact tensorEmpty_pt (fun i : (∅ : Sites A) => (w.cell i).fiber) x

private theorem reindex_bp (r : Rename (Register A)) (h : r.map S = T)
    (x : ∀ i : T, (w.cell i).fiber.TPt) :
    (w.reindex r h).symm.hom.pt (bp w x) = bp w (fun i => x (mapEquiv r h i)) :=
  tensorEquiv_symm_pt (mapEquiv r h) (fun i => (w.cell i).fiber) x

private theorem pageIso_bp (s : Finset ℕ)
    (x : ∀ i : (bits s : Sites A), (w.cell i).fiber.TPt) :
    (w.pageIso s).symm.hom.pt (bp w x) =
      TPt.tensor (X := fun _ : s => w.bit.fiber) (fun i => x (bitsEquiv A s i)) :=
  tensorEquiv_symm_pt (bitsEquiv A s) (fun i => (w.cell i).fiber) x

private theorem depApp {α : Type*} {β : α → Type*} (f : ∀ i, β i)
    {i j} (h : i = j) : f i ≍ f j := by
  cases h; rfl

set_option backward.isDefEq.respectTransparency false in
public instance coherent : w.Coherent where
  merge_assoc d h e k d' h' e' k' :=
    tensorUnion_assoc (fun i => (w.cell i).fiber) d h e k d' h' e' k'
  merge_braid d h k :=
    tensorUnion_braid (fun i => (w.cell i).fiber) d h k
  merge_empty_left S :=
    tensorUnion_empty_left (fun i => (w.cell i).fiber) S
  merge_empty_right S :=
    tensorUnion_empty_right (fun i => (w.cell i).fiber) S
  reindex_one S := by
    apply bp_ext; intro x
    rw [reindex_bp, Iso.symm_refl, Iso.refl_hom, id_pt]
    rfl
  reindex_mul r s hs hr ht := by
    apply bp_ext; intro x
    rw [Iso.symm_trans, Iso.trans_pt, reindex_bp, reindex_bp, reindex_bp]
    rfl
  reindex_congr r s hr hs h := by
    apply bp_ext; intro x
    rw [reindex_bp, reindex_bp]
    apply congrArg
    funext i
    apply eq_of_heq
    apply depApp x
    exact Subtype.ext (h i.property)
  merge_reindex r hs ht hu d h d' h' := by
    apply bp_ext; intro x
    rw [Iso.symm_trans, Iso.trans_pt, reindex_bp, merge_bp, Iso.symm_trans,
      Iso.trans_pt, merge_bp, Iso.tens_symm, Iso.tens_hom, Hom.tens_pt,
      reindex_bp, reindex_bp]
    rfl
  one_reindex a r := by
    apply bp_ext; intro x
    rw [Iso.symm_trans, Iso.trans_pt, reindex_bp, one_bp]
    exact (one_bp w (r a) x).symm
  pageIso_merge d h k := by
    apply bp_ext; intro x
    rw [Iso.symm_trans, Iso.trans_pt, merge_bp, Iso.tens_symm, Iso.tens_hom,
      Hom.tens_pt, pageIso_bp, pageIso_bp, Iso.symm_trans, Iso.trans_pt,
      pageIso_bp, tensorUnion_symm_pt]
    rfl
  pageIso_reindex r e he h := by
    apply bp_ext; intro x
    rw [Iso.symm_trans, Iso.trans_pt, reindex_bp, pageIso_bp, Iso.symm_trans,
      Iso.trans_pt, pageIso_bp, tensorEquiv_symm_pt]
    apply congrArg
    funext i
    apply eq_of_heq
    apply depApp x
    exact Subtype.ext (congrArg Addr.bit (he i))
  pageIso_singleton i h := by
    apply bp_ext; intro x
    rw [Iso.symm_trans, Iso.trans_pt, reindex_bp, pageIso_bp, Iso.symm_trans,
      Iso.trans_pt]
    symm
    apply Iso.symm_pt_of
    rw [tensorOne_pt]
    exact (one_bp w (.bit i) x).symm
  pageIso_empty h := by
    apply bp_ext; intro x
    rw [Iso.symm_trans, Iso.trans_pt, reindex_bp, pageIso_bp, Iso.symm_trans,
      Iso.trans_pt, empty_bp]
    symm
    apply Iso.symm_pt_of
    rw [tensorEmpty_pt]

end OAI.NumberTheory.BSD.C14.Word
