module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPChart
public import OAI.AlgebraicGeometry.ZilberPink.AG.OpenImm

/-!
# Normalized representatives of projective sets
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

variable {I : Type} [Finite I]
variable {s t : Set (CP I)} {i : I}

omit [Finite I] in
lemma slice_mono (i : I) (h : s ⊆ t) : slice i s ⊆ slice i t := by
  rw [slice_image,slice_image]
  exact image_mono (preimage_mono h)

omit [Finite I] in
lemma slice_nonempty : (slice i s).Nonempty ↔ (s ∩ patch i).Nonempty := by
  rw [slice_image,image_nonempty,← image_nonempty (f := Subtype.val),
    image_preimage_eq_inter_range,Subtype.range_val]

omit [Finite I] in
lemma exists_slice_nonempty (hs : s.Nonempty) : ∃ i, (slice i s).Nonempty := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨i,hi⟩ := exists_inChart p
  exact ⟨i,slice_nonempty.mpr ⟨p,hp,hi⟩⟩

omit [Finite I] in
lemma slice_subset_iff :
    slice i s ⊆ slice i t ↔ s ∩ patch i ⊆ t := by
  constructor
  · rintro h p ⟨hp,hi⟩
    have hi' : InChart p i := hi
    obtain ⟨⟨q,hq,hv⟩,_⟩ := h ⟨⟨p,hp,hi'.rep⟩,hi'.normVec_self⟩
    exact hv.unique hi'.rep ▸ hq
  · intro h
    rw [slice_image,slice_image]
    exact image_mono (fun p hp => h ⟨hp,p.property⟩)

omit [Finite I] in
lemma subset_of_slice_subset (h : ∀ i : I, slice i s ⊆ slice i t) : s ⊆ t := by
  intro p hp
  obtain ⟨i,hi⟩ := exists_inChart p
  exact slice_subset_iff.mp (h i) ⟨hp,hi⟩

lemma ZC.slice (h : ZC s) (i : I) : ZC (slice i s) := by
  rw [slice_image]
  exact (h.preimage morph_val).image (closedImm_patchNorm i)

lemma ZLC.slice (h : ZLC s) (i : I) : ZLC (slice i s) := by
  rw [slice_image]
  exact (h.preimage morph_val).image (closedImm_patchNorm i).imm

lemma ZK.slice (h : ZK s) (i : I) : ZK (slice i s) := by
  rw [slice_image]
  exact (h.preimage morph_val).image (closedImm_patchNorm i).morph

lemma Defined.slice (h : Defined s) (i : I) : Defined (slice i s) := by
  rw [slice_image]
  exact (h.preimage qmorph_val).image (qmorph_patchNorm i)

lemma slice_zcl (i : I) (s : Set (CP I)) : slice i (zcl s) = zcl (slice i s) := by
  rw [slice_image,slice_image,(openImm_patch_val i).preimage_zcl,(closedImm_patchNorm i).image_zcl]

lemma zc_of_slice (h : ∀ i : I, ZC (slice i s)) : ZC s := by
  have e : zcl s = s :=
    (subset_of_slice_subset (fun i => by rw [slice_zcl,(h i).zcl_eq])).antisymm subset_zcl
  exact e ▸ zc_zcl

lemma ZI.slice (hs : ZI s) (hn : (slice i s).Nonempty) : ZI (slice i s) := by
  rw [slice_image] at hn ⊢
  exact ((openImm_patch_val i).zi_preimage hs (image_nonempty.mp hn)).image
    (closedImm_patchNorm i).morph

lemma dimZ_slice_le (i : I) (s : Set (CP I)) : dimZ (slice i s) ≤ dimZ s := by
  rw [slice_image,(closedImm_patchNorm i).imm.dimZ_image]
  exact imm_val.dimZ_preimage_le s

lemma ZI.dimZ_slice (hs : ZI s) (hn : (AG.slice i s).Nonempty) : dimZ (AG.slice i s) = dimZ s := by
  rw [slice_image] at hn ⊢
  rw [(closedImm_patchNorm i).imm.dimZ_image]
  exact (openImm_patch_val i).dimZ_preimage hs (image_nonempty.mp hn)

lemma comp_slice_iff {u : Set (I → ℂ)} :
    Comp (slice i s) u ↔ u.Nonempty ∧ ∃ t, Comp s t ∧ slice i t = u := by
  simp only [slice_image,(closedImm_patchNorm i).imm.comp_image_iff,
    (openImm_patch_val i).comp_preimage_iff]
  constructor
  · rintro ⟨_,⟨h,t,ht,rfl⟩,rfl⟩; exact ⟨h.image _,t,ht,rfl⟩
  · rintro ⟨h,t,ht,rfl⟩; exact ⟨_,⟨image_nonempty.mp h,t,ht,rfl⟩,rfl⟩

lemma Comp.slice (h : Comp s t) (hn : (slice i t).Nonempty) : Comp (slice i s) (slice i t) :=
  comp_slice_iff.mpr ⟨hn,t,h,rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
