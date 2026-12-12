module

import Mathlib.Topology.Baire.LocallyCompactRegular
public import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.HolImage
import OAI.AlgebraicGeometry.ZilberPink.AG.Local
import OAI.AlgebraicGeometry.ZilberPink.AG.Birational
import OAI.AlgebraicGeometry.ZilberPink.AG.AnTopology
import OAI.AlgebraicGeometry.ZilberPink.AG.OpenImm
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberUpper
import OAI.NumberTheory.Transcendence.Geo.An.TangentManifold

/-!
# Holomorphic maps with no excess dimension
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y]
variable {f : X → Y}

private lemma section_surjective (hx : ZI (univ : Set X)) (hs : Smooth (model X).π)
    (hf : ∀ x, HolAt f x) (h : zcl (range f) = univ)
    (d : dimZ (univ : Set Y) ≤ dimZ (univ : Set X))
    (g : Y → X) (hg : Morph g) (he : Function.LeftInverse g f) :
    Function.Surjective f := by
  have := hx.connectedSpace
  have := cManifold hs
  have yi := (zi_hol_range hf).zcl
  rw [h] at yi
  have de : dimZ (univ : Set Y) = dimZ (univ : Set X) := d.antisymm (by
    simpa only [image_univ, he.surjective.range_eq] using dimZ_image_le hg univ)
  have hopen (x) (hy : SmoothPt (f x)) : range f ∈ 𝓝 (f x) := by
    have dx := (smoothPt x).hasDim hx
    have dy := hy.hasDim yi
    have := dx.finite_tg
    have := dy.finite_tg
    have im : HolImmersionAt f x := ⟨hf x,g,hg.holAt _,.of_forall he⟩
    have hi : HolIsoAt f x := .of_bijective_dHol_of_hasDim dx dy (hf x)
      ⟨im.injective_dHol, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [dx.finrank_tg, dy.finrank_tg, de])).mp im.injective_dHol⟩
    rw [← hi.map_nhds_eq]
    exact Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun y => mem_range_self y))
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun _ => (hf _).continuousAt
  have hc : IsClosed (range f) := by
    have e : range f = {y | f (g y) = y} := Set.ext fun y => by
      constructor
      · rintro ⟨x,rfl⟩; exact congrArg f (he x)
      · exact fun h => ⟨_,h⟩
    rw [e]
    exact isClosed_eq (cf.comp hg.continuous) continuous_id
  let u := {y : Y | SmoothPt y}
  have hu : ZO u := zo_smoothPt
  have ui : ZI u := by
    rw [← zi_zcl, zcl_smoothPt]; exact yi
  have : ConnectedSpace u :=
    isConnected_iff_connectedSpace.mp (ui.connected_of_zlc hu.zlc)
  have hh : IsClopen ((Subtype.val : u → Y) ⁻¹' range f) := by
    refine ⟨hc.preimage continuous_subtype_val, isOpen_iff_mem_nhds.mpr ?_⟩
    rintro ⟨y,hy⟩ ⟨x,hx⟩
    change f x = y at hx
    subst y
    exact continuous_subtype_val.continuousAt (hopen x hy)
  have hn : ((Subtype.val : u → Y) ⁻¹' range f).Nonempty := by
    by_contra ne
    have e := zcl_minimal (s := range f) (fun y hy hyu => ne ⟨⟨y,hyu⟩,hy⟩) hu.compl
    rw [h] at e
    obtain ⟨y,hy⟩ := ui.nonempty
    exact e trivial hy
  exact fun y => closure_minimal (s := u) (t := range f)
    (fun z hz => (hh.eq_univ hn).symm.subset (mem_univ (⟨z,hz⟩ : u))) hc (dense_smoothPt y)

lemma morph_of_hol_dimZ (hx : ZI (univ : Set X)) (hs : Smooth (model X).π)
    (hf : ∀ x, HolAt f x)
    (d : dimZ (range (fun x => (x, f x))) ≤ dimZ (univ : Set X)) :
    Morph f := by
  let s := zcl (range (fun x => (x, f x)))
  have sc : ZC s := zc_zcl
  have : Fact (ZLC s) := ⟨sc.zlc⟩
  let i (x) : s := ⟨(x, f x), subset_zcl (mem_range_self x)⟩
  let p (y : s) := y.val.1
  have hi (x) : HolAt i x := regAt_subtype.mpr (regAt_id.prodMk (hf _))
  have e : zcl (range i) = univ := by
    apply image_injective.mpr Subtype.val_injective
    rw [sc.closedImm_val.image_zcl, ← range_comp, image_univ, Subtype.range_val]
    rfl
  have hp : Morph p := morph_fst.comp morph_val
  have he : Function.LeftInverse p i := fun _ => rfl
  have sur := section_surjective hx hs hi e (by rwa [dimZ_subtype, dimZ_zcl]) p hp he
  have := hx.connectedSpace
  have := cManifold hs
  have ip := hp.isoMorph_of_normal ⟨by
    intro a b
    obtain ⟨x,rfl⟩ := sur a
    obtain ⟨y,rfl⟩ := sur b
    rw [he _, he _]
    exact congrArg i, he.surjective⟩
      (e ▸ (zi_hol_range hi).zcl) (normalVar_of_smooth hs)
  have mi : Morph i := ip.imm.morph_of_comp Morph.id
  exact morph_snd.comp (morph_val.comp mi)

lemma morph_of_hol_countable (hs : Smooth (model X).π)
    (hf : ∀ x, HolAt f x) {ι : Type*} [Countable ι] (r : ι → Set (X × Y))
    (hr : ∀ i, ZK (r i)) (hc : ∀ i x, {y | (x,y) ∈ r i}.Countable)
    (h : ∀ x, ∃ i, (x, f x) ∈ r i) : Morph f := by
  apply Morph.of_morphAt
  intro x
  let s := connectedComponent x
  have o : ZO s := zo_connectedComponent x
  refine ⟨s, o, mem_connectedComponent, ?_⟩
  have sm := o.openImm_val.smooth hs
  have : ConnectedSpace s := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have := cManifold sm
  have hol (t : s) : HolAt (s.domRestrict f) t := (hf t).comp regAt_subtype_val
  apply morph_of_hol_dimZ (zi_univ_of_smooth sm) sm hol
  let R (i) := (fun p : s × Y => (p.1.val,p.2)) ⁻¹' r i
  obtain ⟨i,hi⟩ := hol_range_subset_of_iUnion (fun t => regAt_id.prodMk (hol t))
    (s := fun i => zcl (R i)) (fun _ => zc_zcl) (by
      rintro _ ⟨t,rfl⟩
      obtain ⟨i,hi⟩ := h t
      exact mem_iUnion.mpr ⟨i,subset_zcl hi⟩)
  refine (dimZ_mono_zcl hi).trans ?_
  have rk : ZK (R i) := (hr i).preimage (by fun_prop)
  rw [← morph_fst.dimZ_image_countable rk Subset.rfl]
  · exact dimZ_mono (subset_univ _)
  intro t _
  refine ((hc i t).image (Prod.mk t)).mono ?_
  rintro ⟨t',y⟩ ⟨hm,he⟩
  change t' = t at he
  subst t'
  exact ⟨y,hm,rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
