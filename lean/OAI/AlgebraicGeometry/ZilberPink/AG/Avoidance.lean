module

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import OAI.AlgebraicGeometry.ZilberPink.AG.Generic
public import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity
public import OAI.AlgebraicGeometry.ZilberPink.AG.AnTopology

/-!
# Countable avoidance and density
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory hiding IsConnected IsPreconnected
open _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X : Type} [Var X] {s t : Set X}
  {ι : Sort*} [Countable ι]

lemma ZI.dense_iInter_zk (h : ZI s) {a : ι → Set X}
    (ha : ∀ i, ZK (a i)) (he : ∀ i, h.eta ∈ sch (a i)) :
    Dense ((Subtype.val : AG.zcl s → X) ⁻¹' ⋂ i, a i) := by
  choose u hu hn k using fun i => (h.eta_mem_sch_iff (ha i)).mp (he i)
  have : LocallyCompactSpace (AG.zcl s) := zc_zcl.isClosed.locallyCompactSpace
  have d (i : ι) : Dense ((Subtype.val : AG.zcl s → X) ⁻¹' u i) := by
    intro x
    rw [closure_subtype, image_preimage_eq_inter_range, Subtype.range_val, inter_comm,
      (zc_zcl.zk.inter (hu i).zk).closure_eq,
      h.zcl.zcl_inter (hu i) ((hn i).mono (inter_subset_inter_left _ subset_zcl)),
      zcl_zcl]
    exact x.2
  refine (dense_iInter_of_isOpen (fun i => (hu i).isOpen.preimage continuous_subtype_val) d).mono ?_
  intro x hx
  exact mem_iInter.mpr fun i => k i ⟨x.2,mem_iInter.mp hx i⟩

lemma exists_mem_of_mem_sch (p : (model X).X) {a : ι → Set X}
    (ha : ∀ i, ZK (a i)) (he : ∀ i, p ∈ sch (a i)) : ∃ x, ∀ i, x ∈ a i := by
  obtain ⟨s,hs,h,rfl⟩ := exists_closed_eta p
  have := h.zcl.nonempty.to_subtype
  obtain ⟨x,hx⟩ := (h.dense_iInter_zk ha he).nonempty
  exact ⟨_,mem_iInter.mp hx⟩

lemma exists_match_sch (p : (model X).X) {a : ι → Set X} (ha : ∀ i, ZK (a i)) :
    ∃ x, ∀ i, x ∈ a i ↔ p ∈ sch (a i) := by
  classical
  let b i := if p ∈ sch (a i) then a i else (a i)ᶜ
  obtain ⟨x,hx⟩ := exists_mem_of_mem_sch (a := b) p
    (fun i => by unfold b; split; exact ha i; exact (ha i).compl)
    (fun i => by unfold b; split; assumption; rwa [sch_compl (ha i)])
  refine ⟨x, fun i => ?_⟩
  specialize hx i
  unfold b at hx
  split at hx
  · exact iff_of_true hx (by assumption)
  · exact iff_of_false hx (by assumption)

lemma ZI.exists_avoid (h : ZI s) (hs : ZK s) {a : ι → Set X}
    (ha : ∀ i, ZC (a i)) (hne : ∀ i, ¬ s ⊆ a i) :
    ∃ x ∈ s, ∀ i, x ∉ a i := by
  by_cases hi : Nonempty ι
  · obtain ⟨x,hx⟩ := exists_mem_of_mem_sch h.eta (fun i => hs.sdiff (ha i).zk)
      (fun i => by rw [sch_sdiff hs (ha i).zk,mem_sdiff, h.eta_mem_sch_closed (ha i)];
                   exact ⟨h.eta_mem_sch hs,hne i⟩)
    exact ⟨x,(hx hi.some).1,fun i => (hx i).2⟩
  · obtain ⟨x,hx⟩ := h.nonempty
    exact ⟨x,hx,fun i => (hi ⟨i⟩).elim⟩

lemma ZI.subset_iUnion_countable (h : ZI s) (hs : ZK s) {a : ι → Set X}
    (ha : ∀ i, ZC (a i)) (hsub : s ⊆ ⋃ i, a i) :
    ∃ i, s ⊆ a i := by
  by_contra! hn
  obtain ⟨x,hx,k⟩ := h.exists_avoid hs ha hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hsub hx)
  exact k i hi

lemma ZI.connected (h : ZI s) (hs : ZK s) : IsConnected s := by
  obtain ⟨u,hu,hn,k⟩ := h.exists_open hs
  have eq : s ∩ u = AG.zcl s ∩ u :=
    (inter_subset_inter_left _ subset_zcl).antisymm (subset_inter k inter_subset_right)
  have lc : ZLC (s ∩ u) := eq.symm ▸ zc_zcl.zlc.inter hu.zlc
  refine ((h.inter hu hn).connected_of_zlc lc).subset_closure inter_subset_left ?_
  rw [lc.zk.closure_eq]
  exact h.subset_zcl_inter hu hn

lemma ZK.finite_of_countable (hs : ZK s) (hc : s.Countable) : s.Finite := by
  have := hc.to_subtype
  rw [← iUnion_components s]
  refine (components s).finite_toSet.biUnion ?_
  intro t ht
  have k := mem_components.mp ht
  obtain ⟨x,hx⟩ := k.zi.subset_iUnion_countable (k.zk hs)
    (fun x : s => zc_singleton (x := x.val)) (fun y hy => mem_iUnion.mpr ⟨⟨y,k.subset hy⟩,rfl⟩)
  exact (finite_singleton _).subset hx

end OAI.AlgebraicGeometry.ZilberPink.AG
