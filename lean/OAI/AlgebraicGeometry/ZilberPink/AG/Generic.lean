module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Dimension

/-!
# Generic points and constructible sets
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

attribute [local instance high] zar

variable {X : Type} [Var X] {s t u : Set X}

lemma schClosure_subset_iff {a : Set (model X).X} (ha : IsClosed a) :
    schClosure s ⊆ a ↔ s ⊆ supp ⁻¹' a :=
  (ha.closure_subset_iff).trans image_subset_iff

lemma schClosure_subset_schClosure_iff :
    schClosure s ⊆ schClosure t ↔ s ⊆ zcl t := by
  rw [schClosure_subset_iff isClosed_schClosure, preimage_schClosure]

lemma ZI.eta_mem_closed (h : ZI s) {a : Set (model X).X} (ha : IsClosed a) :
    h.eta ∈ a ↔ s ⊆ supp ⁻¹' a := by
  rw [← schClosure_subset_iff ha, ← h.generic.def,
    ha.closure_subset_iff, singleton_subset_iff]

lemma ZI.eta_mem_sch_closed (h : ZI s) (ht : ZC t) :
    h.eta ∈ sch t ↔ s ⊆ t := by
  rw [h.eta_mem_closed ht.sch_closed, ht.zk.preimage_sch]

lemma ZI.eta_mem_sch_open (h : ZI s) (ht : ZO t) :
    h.eta ∈ sch t ↔ (s ∩ t).Nonempty := by
  rw [← not_iff_not, ← mem_compl_iff, ← sch_compl ht.zk, h.eta_mem_sch_closed ht.compl,
    subset_compl_iff_disjoint_right, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]

lemma ZI.eta_mem_sch_iff (h : ZI s) (ht : ZK t) :
    h.eta ∈ sch t ↔ ∃ u, ZO u ∧ (s ∩ u).Nonempty ∧ AG.zcl s ∩ u ⊆ t := by
  constructor
  · intro he
    obtain ⟨_,⟨a,b,ha,hb,rfl⟩,⟨hae,hbe⟩,k⟩ := exists_lc_mem ht.sch_constr he
    have hu : ZO (supp ⁻¹' a) := ha.preimage supp_isEmbedding.continuous
    refine ⟨_,hu,(h.eta_mem_sch_open hu).mp (by
      rwa [sch_preimage_supp (constr_open ha)]), ?_⟩
    rintro x ⟨hx,hxa⟩
    have b' : AG.zcl s ⊆ supp ⁻¹' b :=
      zcl_minimal ((h.eta_mem_closed hb).mp hbe) (hb.preimage supp_isEmbedding.continuous)
    exact ht.preimage_sch.subset (k ⟨hxa,b' hx⟩)
  · rintro ⟨u,hu,hn,k⟩
    refine (sch_subset_sch (zc_zcl.zk.inter hu.zk) ht).mpr k ?_
    rw [sch_inter zc_zcl.zk hu.zk,sch_zcl]
    exact ⟨h.generic.mem,(h.eta_mem_sch_open hu).mpr hn⟩

lemma ZI.eta_mem_sch (h : ZI s) (hs : ZK s) : h.eta ∈ sch s := by
  by_contra w
  obtain ⟨u,hu,⟨x,hx,hxu⟩,k⟩ := (h.eta_mem_sch_iff hs.compl).mp (by rw [sch_compl hs]; exact w)
  exact k ⟨subset_zcl hx,hxu⟩ hx

lemma ZI.exists_open (h : ZI s) (hs : ZK s) :
    ∃ u, ZO u ∧ (s ∩ u).Nonempty ∧ AG.zcl s ∩ u ⊆ s :=
  (h.eta_mem_sch_iff hs).mp (h.eta_mem_sch hs)

lemma ZI.eta_eq_iff (hs : ZI s) (ht : ZI t) :
    hs.eta = ht.eta ↔ AG.zcl s = AG.zcl t := by
  constructor
  · intro e
    rw [← preimage_schClosure, ← preimage_schClosure, ← hs.generic.def, ← ht.generic.def, e]
  · intro e
    exact hs.generic.eq (by rw [← sch_zcl,e,sch_zcl]; exact ht.generic)

lemma ZI.eta_zcl (h : ZI s) : h.zcl.eta = h.eta := (eta_eq_iff ..).mpr zcl_zcl

lemma dimZ_boundary_lt (hs : ZK s) (hn : (zcl s \ s).Nonempty) :
    dimZ (zcl s \ s) < dimZ s := by
  obtain ⟨t,ht,d⟩ := exists_comp_dimZ hn
  obtain ⟨u,hu,h⟩ := ht.zi.exists_comp_zcl (ht.subset.trans sdiff_subset)
  by_contra! hle
  have e := hu.zi.zcl_eq_zcl_of_dimZ ht.nonempty h
    ((dimZ_mono hu.subset).trans (hle.trans d.symm.le))
  have a : ht.zi.eta ∈ sch s := by
    rw [(ht.zi.eta_eq_iff hu.zi).mpr e]
    exact (sch_subset_sch (hu.zk hs) hs).mpr hu.subset (hu.zi.eta_mem_sch (hu.zk hs))
  obtain ⟨v,hv,⟨x,hxt,hxv⟩,k⟩ := (ht.zi.eta_mem_sch_iff hs).mp a
  exact (ht.subset hxt).2 (k ⟨subset_zcl hxt,hxv⟩)

lemma dimZ_le_iff_sch (hs : ZK s) (n : ℕ) :
    dimZ s ≤ n ↔ ∀ x ∈ sch s, Order.height x ≤ n := by
  constructor
  · intro h x hx
    apply (dimZ_le_iff n).mp h
    rw [← closure_sch hs]
    exact subset_closure hx
  · intro h
    rw [dimZ_le_iff_comp]
    intro t ht
    rw [← Nat.cast_le (α := ℕ∞), ← ht.zi.height_eta]
    exact h _ ((sch_subset_sch (ht.zk hs) hs).mpr ht.subset (ht.zi.eta_mem_sch (ht.zk hs)))

lemma zcl_boundary_ssubset (hs : ZK s) (hne : s.Nonempty) : zcl (zcl s \ s) ⊂ zcl s := by
  refine ⟨zcl_minimal sdiff_subset zc_zcl, fun h => ?_⟩
  have hn : (zcl s \ s).Nonempty :=
    (closure_nonempty_iff).mp (hne.mono (subset_zcl.trans h))
  exact (dimZ_boundary_lt hs hn).not_ge (dimZ_mono_zcl (subset_zcl.trans h))

lemma exists_closed_eta (p : (model X).X) :
    ∃ s : Set X, ZC s ∧ ∃ h : ZI s, h.eta = p := by
  let a := closure ({p} : Set _)
  have c : IsClosed a := isClosed_closure
  have i : IsIrreducible a := isIrreducible_singleton.closure
  have hs : ZC (supp ⁻¹' a) := c.preimage supp_isEmbedding.continuous
  have e : schClosure (supp ⁻¹' a) = a := by
    rw [← hs.sch_eq, sch_preimage_supp (constr_closed c)]
  have h : ZI (supp ⁻¹' a) := isIrreducible_schClosure.mp (e.symm ▸ i)
  exact ⟨_,hs,h,h.generic.eq (by rw [e]; exact isGenericPoint_closure)⟩

lemma ZI.eta_mem_sch_iff_dense (h : ZI s) (ht : ZK t) :
    h.eta ∈ sch t ↔ AG.zcl (s ∩ t) = AG.zcl s := by
  rw [h.eta_mem_sch_iff ht]
  constructor
  · rintro ⟨u,hu,hn,k⟩
    refine (zcl_mono inter_subset_left).antisymm ?_
    exact (h.zcl_inter hu hn).symm.subset.trans (zcl_mono fun x hx =>
      ⟨hx.1,k ⟨subset_zcl hx.1,hx.2⟩⟩)
  · intro e
    rw [← h.eta_mem_sch_iff ht]
    by_contra hz
    obtain ⟨u,hu,⟨x,hxs,hxu⟩,k⟩ := (h.eta_mem_sch_iff ht.compl).mp (by rw [sch_compl ht]; exact hz)
    have v : AG.zcl s ⊆ uᶜ := e ▸ zcl_minimal
      (fun y hy hyu => k ⟨subset_zcl hy.1,hyu⟩ hy.2) hu.compl
    exact v (subset_zcl hxs) hxu

end OAI.AlgebraicGeometry.ZilberPink.AG
