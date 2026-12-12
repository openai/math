module

public import OAI.AlgebraicGeometry.ZilberPink.AG.MoreImm

/-!
# Immersions and closure/irreducible components
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {s : Set Y} {u : Set X} {f : X → Y}

lemma ClosedImm.image_zcl (hf : ClosedImm f) (u : Set X) :
    f '' zcl u = zcl (f '' u) :=
  (image_zcl_subset hf.morph).antisymm (zcl_minimal (image_mono subset_zcl) (zc_zcl.image hf))

lemma Imm.dimZ_preimage_inter (hf : Imm f) (s : Set Y) :
    dimZ (f ⁻¹' s) = dimZ (s ∩ range f) := by
  rw [← hf.dimZ_image,image_preimage_eq_inter_range]

lemma Imm.dimZ_preimage_le (hf : Imm f) (s : Set Y) :
    dimZ (f ⁻¹' s) ≤ dimZ s := by
  rw [hf.dimZ_preimage_inter]
  exact dimZ_mono inter_subset_left

namespace OpenImm

attribute [local instance high] zar

lemma preimage_zcl (hf : OpenImm f) (s : Set Y) :
    f ⁻¹' zcl s = zcl (f ⁻¹' s) :=
  hf.zIsOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage hf.morph.zcontinuous s

lemma zi_preimage (hf : OpenImm f) (hs : ZI s) (hn : (f ⁻¹' s).Nonempty) : ZI (f ⁻¹' s) := by
  rw [← hf.imm.zi_image_iff,image_preimage_eq_inter_range]
  exact hs.inter hf.zo_range (by rw [← image_preimage_eq_inter_range]; exact hn.image f)

lemma dimZ_preimage (hf : OpenImm f) (hs : ZI s) (hn : (f ⁻¹' s).Nonempty) :
    dimZ (f ⁻¹' s) = dimZ s := by
  rw [hf.imm.dimZ_preimage_inter]
  exact hs.dimZ_inter hf.zo_range (by rw [← image_preimage_eq_inter_range]; exact hn.image f)

lemma comp_preimage_iff (hf : OpenImm f) :
    Comp (f ⁻¹' s) u ↔ u.Nonempty ∧ ∃ t, Comp s t ∧ f ⁻¹' t = u := by
  rw [← hf.imm.comp_image_image_iff,image_preimage_eq_inter_range,comp_inter_iff hf.zo_range,
    image_nonempty]
  simp only [← image_preimage_eq_inter_range, (image_injective.mpr hf.imm.injective).eq_iff]
  simp only [eq_comm]

end OpenImm

end OAI.AlgebraicGeometry.ZilberPink.AG
