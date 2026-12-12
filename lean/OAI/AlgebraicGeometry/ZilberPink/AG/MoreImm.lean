module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Dimension

/-!
# More operations for immersions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {s t : Set X} {f : X → Y}

lemma Imm.comp_image_image_iff (hf : Imm f) :
    Comp (f '' s) (f '' t) ↔ Comp s t := by
  constructor
  · exact fun h => ⟨hf.zi_image_iff.mp h.zi,(image_subset_image_iff hf.injective).mp h.subset,fun _ i a b =>
      image_injective.mpr hf.injective (h.maximal (hf.zi_image_iff.mpr i) (image_mono a)
        (image_mono b))⟩
  · intro h
    refine ⟨hf.zi_image_iff.mpr h.zi,image_mono h.subset,?_⟩
    intro u i a b
    obtain ⟨v,k,rfl⟩ := subset_image_iff.mp b
    exact congrArg _ (h.maximal (hf.zi_image_iff.mp i) ((image_subset_image_iff hf.injective).mp a)
      k)

lemma Imm.comp_image_iff (hf : Imm f) {u : Set Y} :
    Comp (f '' s) u ↔ ∃ t, Comp s t ∧ f '' t = u := by
  constructor
  · intro h
    obtain ⟨t,_,rfl⟩ := subset_image_iff.mp h.subset
    exact ⟨_,hf.comp_image_image_iff.mp h,rfl⟩
  · rintro ⟨_,h,rfl⟩; exact hf.comp_image_image_iff.mpr h

lemma Imm.dimZ_preimage (hf : Imm f) {u : Set Y} (h : u ⊆ range f) :
    dimZ (f ⁻¹' u) = dimZ u := by
  rw [← hf.dimZ_image, image_preimage_eq_of_subset h]

lemma dimZ_preimage_val [Fact (ZLC s)] (t : Set X) :
    dimZ ((Subtype.val : s → X) ⁻¹' t) = dimZ (t ∩ s) := by
  rw [← imm_val.dimZ_image, image_preimage_eq_inter_range,Subtype.range_val]

lemma zi_univ_subtype [Fact (ZLC s)] : ZI (univ : Set s) ↔ ZI s := by
  rw [← imm_val.zi_image_iff, image_univ,Subtype.range_val]

lemma ZI.dimZ_inter (hs : ZI s) (ht : ZO t) (h : (s ∩ t).Nonempty) :
    dimZ (s ∩ t) = dimZ s := by
  rw [← dimZ_zcl,hs.zcl_inter ht h,dimZ_zcl]

end OAI.AlgebraicGeometry.ZilberPink.AG
