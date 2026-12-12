module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Affine

/-!
# Lifting optima by correspondences
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)
open OAI.NumberTheory.Transcendence.Analytic _root_.AlgebraicGeometry.PSpace

variable {S : Type} [Var S] {special : Set S → Prop}
variable {n : ℕ} {j : S → CP (Fin n)}

namespace AffineCorrespondence

variable (b : AffineCorrespondence special j)

def Lifts (Y Z : Set S) : Prop :=
  ∃ W, b.T.Opt (b.Q ∩ b.f ⁻¹' Y) W ∧
        zcl (b.f '' W) ∩ Y = Z ∧ b.T.defectZ W = defect special Z

attribute [local instance high] zar in
lemma lifts_of_subset {Y Z : Set S} (h : Optimal special Y Z)
    {U : Set (b.T.Room n)} (hi : ZI U) (hs : U ⊆ b.Q ∩ b.f ⁻¹' Y)
    (hz : Z ⊆ zcl (b.f '' U)) (hd : b.T.defectZ U ≤ defect special Z) :
    b.Lifts Y Z := by
  obtain ⟨W,hW,hUW,hle⟩ := b.T.opt_ge hi hs
  have hq := hW.subset.trans inter_subset_left
  have hy := image_subset_iff.mpr (hW.subset.trans inter_subset_right)
  have irr : ZI (b.f '' W) :=
    IsIrreducible.image hW.irr _ (b.cont.mono hq)
  have hz' := hz.trans (zcl_mono (image_mono hUW))
  have k := b.le hW.irr hq
  have w := hle.trans hd
  refine ⟨W,hW,h.best (amplitude_stable _) irr hy hz' ?_, w.antisymm ?_⟩
  · rw [← defect_cast, ← defect_cast]
    exact k.trans w
  · rw [defect_cast] at k ⊢
    exact (h.min (amplitude_stable _) irr hy hz').trans k

end AffineCorrespondence

namespace Bridge
variable [Nonempty S] (b : Bridge special) (hj : Imm j) {Y Z : Set S}

lemma lifts_chart (i : Fin n) (h : Optimal special Y Z)
    {W : Set (S × b.T.Pow 1)} (hi : ZI W) (hs : W ⊆ b.Q)
    (hc : Prod.fst '' W ⊆ j ⁻¹' patch i) (hy : Prod.fst '' W ⊆ Y)
    (hz : Z ⊆ zcl (Prod.fst '' W))
    (hd : (b.T.a (Prod.snd '' W) : ℤ) - dimZ W ≤ defect special Z) :
    (b.affine i hj).Lifts Y Z := by
  have : W ⊆ range (b.src (j := j) (i := i)) := by
    intro w hw
    exact ⟨(⟨w.1, hc ⟨w,hw,rfl⟩⟩,w.2),rfl⟩
  rw [← image_univ] at this
  obtain ⟨V, -, rfl⟩ := subset_image_iff.mp this
  have : Fact _ := ⟨(hj.morph.zo_patch i).zlc⟩
  rw [← b.toS_image i hj] at hy hz
  rw [← b.tgt_defectZ i hj] at hd
  refine (b.affine i hj).lifts_of_subset h (U := b.tgt '' V) ?_ ?_ hz hd
  · exact (b.imm_tgt i hj).zi_image_iff.mpr ((b.imm_src i).zi_image_iff.mp hi)
  · exact subset_inter (image_mono (image_subset_iff.mp hs)) (image_subset_iff.mp hy)

attribute [local instance high] zar in
lemma lifts (hy : ZLC Y) (h : Optimal special Y Z)
    {W : Set (S × b.T.Pow 1)} (hi : ZI W) (hs : W ⊆ b.Q)
    (hz : zcl (Prod.fst '' W) = zcl Z)
    (hd : (b.T.a (Prod.snd '' W) : ℤ) - dimZ W ≤ defect special (zcl Z)) :
    ∃ i, (b.affine i hj).Lifts Y Z := by
  obtain ⟨u,c,ou,cc,rfl⟩ := hy
  obtain ⟨z,hz'⟩ := h.nonempty
  obtain ⟨i,hzI⟩ := exists_inChart (j z)
  let v := u ∩ j ⁻¹' patch i
  have ov : ZO v := ZO.inter ou (hj.morph.zo_patch i)
  let V := W ∩ Prod.fst ⁻¹' v
  have ne : V.Nonempty := by
    have k : z ∈ zcl (Prod.fst '' W) := hz.symm ▸ subset_zcl hz'
    obtain ⟨_,hx,w,hw,rfl⟩ := mem_closure_iff.mp k v ov ⟨(h.subset hz').1,hzI⟩
    exact ⟨w,hw,hx⟩
  have e : zcl V = zcl W := hi.zcl_inter (ov.preimage morph_fst) ne
  have eq : zcl (Prod.fst '' V) = zcl Z := by
    rw [← zcl_image_zcl morph_fst, e, zcl_image_zcl morph_fst,hz]
  have sub : Prod.fst '' V ⊆ v := image_subset_iff.mpr inter_subset_right
  refine ⟨i,b.lifts_chart hj i h (hi.of_zcl_eq e)
    (inter_subset_left.trans hs) (sub.trans inter_subset_right) ?_ ?_ ?_⟩
  · refine subset_inter (sub.trans inter_subset_left) (subset_zcl.trans ?_)
    rw [eq]
    exact zcl_minimal (h.subset.trans inter_subset_right) cc
  · rw [eq]; exact subset_zcl
  · rw [defect_zcl] at hd
    rw [← dimZ_zcl, e, dimZ_zcl]
    refine le_trans (sub_le_sub_right ?_ _) hd
    exact_mod_cast amplitude_mono (b.T.special 1)
      (image_mono (show V ⊆ W from inter_subset_left) (f := Prod.snd))

end Bridge

lemma Transfer.affine {P : Bridge special → Prop} {R : AffineCorrespondence special j → Prop}
    (h : Transfer special P) (hj : Imm j)
    (hr : ∀ [Nonempty S] (b : Bridge special), P b → ∀ i, R (b.affine i hj)) :
    AffineTransfer special j R := by
  classical
  cases isEmpty_or_nonempty S
  · exact ⟨∅,by simp,fun _ _ _ hz => by obtain ⟨x,-⟩ := hz.nonempty; exact isEmptyElim x⟩
  obtain ⟨L,hL,hl⟩ := h
  refine ⟨(L ×ˢ Finset.univ).image (fun p => p.1.affine p.2 hj), ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨b,i⟩,hbi,rfl⟩ := Finset.mem_image.mp ha
    exact hr b (hL b (Finset.mem_product.mp hbi).1) i
  · intro Y Z hy hz
    obtain ⟨b,hb,W,hi,hs,hc,hd⟩ := hl (zcl Z) hz.irr.zcl zc_zcl
    obtain ⟨i,hi⟩ := b.lifts hj hy hz hi hs hc hd
    exact ⟨_,Finset.mem_image.mpr ⟨(b,i),
      Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩,rfl⟩,hi⟩
