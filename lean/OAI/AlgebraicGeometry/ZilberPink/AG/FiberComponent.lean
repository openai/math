module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Generic
public import OAI.AlgebraicGeometry.ZilberPink.AG.MoreImm
import OAI.AlgebraicGeometry.ZilberPink.AG.Coheight

/-!
# Dimension lower bound for components of preimages
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {s u : Set X} {t : Set Y} {f : X → Y}

@[simp] lemma schClosure_univ : schClosure (univ : Set X) = univ := by
  rw [← zc_univ.sch_eq,sch_univ]

lemma height_add_coheight_le (ξ : (model X).X) :
    Order.height ξ + Order.coheight ξ ≤ dimZ (univ : Set X) := by
  obtain ⟨η,_,_,e⟩ := (model X).π.exists_height_eq_height_add_coheight ξ
  rw [← e]
  exact height_le_dimZ (by simp)

lemma ZI.height_add_coheight (h : ZI (univ : Set X)) (ξ : (model X).X) :
    Order.height ξ + Order.coheight ξ = dimZ (univ : Set X) := by
  refine (height_add_coheight_le ξ).antisymm ?_
  rw [← h.height_eta]
  exact (model X).π.height_le_height_add_coheight (h.generic.specializes (by simp))

/-- At generic points of components of a saturated set, the local codimension
cannot exceed the local codimension at the image. -/
lemma comp_coheight_le (hf : Morph f) (hs : Comp (f ⁻¹' t) s) :
    Order.coheight hs.zi.eta ≤ Order.coheight (hs.zi.image hf).eta := by
  rw [hs.zi.eta_image hf]
  apply coheight_le_of_fiber
  intro ξ h e
  obtain ⟨u,hu,hn,k⟩ := hs.exists_open
  have m : ξ ∈ sch u :=
    Specializes.mem_open h hu.sch_open ((hs.zi.eta_mem_sch_open hu).mpr hn)
  suffices ξ ∈ schClosure s from Specializes.antisymm h (hs.zi.generic.specializes this) |>.eq
  by_contra w
  have z := hu.zk.sdiff (zc_zcl (s := s)).zk
  have a : (hs.zi.image hf).eta ∈ sch (f '' (u \ zcl s)) := by
    rw [sch_image hf z, sch_sdiff hu.zk zc_zcl.zk, sch_zcl,hs.zi.eta_image hf, ← e]
    exact mem_image_of_mem _ ⟨m,w⟩
  obtain ⟨_,_,⟨y,hy,hy'⟩,k'⟩ := ((hs.zi.image hf).eta_mem_sch_iff (z.image hf)).mp a
  obtain ⟨x,⟨hxu,n⟩,rfl⟩ := k' ⟨subset_zcl hy,hy'⟩
  exact n (subset_zcl (k ⟨image_subset_iff.mpr hs.subset hy,hxu⟩))

private lemma bound (hf : Morph f) (hx : ZI (univ : Set X)) (hs : Comp (f ⁻¹' t) s) :
    dimZ (univ : Set X) + dimZ (f '' s) ≤ dimZ (univ : Set Y) + dimZ s := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_add, ← hx.height_add_coheight hs.zi.eta,
    hs.zi.height_eta, add_comm _ (Order.coheight _), add_right_comm, ← (hs.zi.image hf).height_eta]
  apply add_le_add_left
  rw [add_comm]
  exact (add_le_add_right (comp_coheight_le hf hs) _).trans (height_add_coheight_le _)

/-- The fiber bound. Works also over arbitrary (not necessarily
constructible) sets. -/
lemma Morph.dimZ_comp_preimage (hf : Morph f) (hs : ZLC s) (hi : ZI s)
    (hu : Comp (s ∩ f ⁻¹' t) u) :
    dimZ s + dimZ (f '' u) ≤ dimZ (f '' s) + dimZ u := by
  have : Fact (ZLC s) := ⟨hs⟩
  let v := zcl (f '' s)
  have : Fact (ZLC v) := ⟨zc_zcl.zlc⟩
  let g (x : s) : v := ⟨f x,subset_zcl (mem_image_of_mem _ x.prop)⟩
  have hg : Morph g := morph_subtype_iff.mpr (hf.comp morph_val)
  have e : s ∩ f ⁻¹' t = Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹' t)) := by
    change _ = Subtype.val '' ((Subtype.val : s → X) ⁻¹' (f ⁻¹' t))
    rw [image_preimage_eq_inter_range,Subtype.range_val,inter_comm]
  rw [e,imm_val.comp_image_iff] at hu
  obtain ⟨w,h,rfl⟩ := hu
  have k := bound hg (zi_univ_subtype.mpr hi) h
  rw [dimZ_subtype,dimZ_subtype,← imm_val.dimZ_image (g '' w),image_image] at k
  rw [imm_val.dimZ_image,image_image,← dimZ_zcl (s := f '' s)]
  exact k

lemma Morph.dimZ_comp_lower (hf : Morph f) (hs : ZLC s) (hi : ZI s)
    (hu : Comp (s ∩ f ⁻¹' t) u) :
    dimZ s ≤ dimZ (f '' s) + dimZ u :=
  (Nat.le_add_right _ _).trans (hf.dimZ_comp_preimage hs hi hu)

end OAI.AlgebraicGeometry.ZilberPink.AG
