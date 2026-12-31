module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasClosed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Finite partitions of unity on closed manifolds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Closed

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

variable {d : ℕ} {M : Atlas d}

private theorem local_bump (h : M.Closed) (p : M) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ f : M → ℝ, (∀ c ∈ M.charts, COn ⊤ (f ∘ c.pt) c.box) ∧
      tsupport f ⊆ U ∧ (∀ q, 0 ≤ f q) ∧ ∀ᶠ q in 𝓝 p, 0 < f q := by
  classical
  obtain ⟨a, ha, hp⟩ := h.good.cover p (h.pts.symm ▸ mem_univ _)
  have v := h.good.valid ha
  have dom (q) (hq : q ∈ a.dom) : a.dom ∈ 𝓝 q := by
    simpa only [h.pts, nhdsWithin_univ] using v.isOpen.2 q hq
  have bx := (h.isOpen a ha).mem_nhds (v.maps hp)
  have hc := (v.inv_cont _ (v.maps hp)).continuousAt bx
  have hu : U ∈ 𝓝 (a.pt (a.coord p)) := by rwa [v.left hp]
  obtain ⟨g, hs, hk, hg, hb, he⟩ := exists_contDiff_tsupport_subset
    (n := ⊤) (inter_mem bx (hc.preimage_mem_nhds hu))

  let f (q : M) := if q ∈ a.dom then g (a.coord q) else 0
  have ts : tsupport f ⊆ a.pt '' tsupport g := by
    have hk' := hk.image_of_continuousOn (v.inv_cont.mono (fun x hx => (hs hx).1))
    refine closure_minimal ?_ hk'.isClosed
    rintro q (hq : f q ≠ 0)
    unfold f at hq
    split at hq
    · exact ⟨_, subset_tsupport _ hq, v.left ‹_›⟩
    · exact (hq rfl).elim
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro c hh x hx
    have vc := h.good.valid hh
    have cx := (vc.inv_cont x hx).continuousAt ((h.isOpen c hh).mem_nhds hx)
    by_cases hx' : c.pt x ∈ a.dom
    · have reg := (h.good.compat hh ha _ (vc.inv_maps hx) hx').1
      rw [vc.right hx, max_eq_right le_top] at reg
      obtain ⟨g', heq, hreg⟩ := reg
      rw [(h.isOpen c hh).nhdsWithin_eq hx] at heq hreg
      have cc := hreg.self_of_nhds.congr_of_eventuallyEq heq.symm
      refine (hg.contDiffAt.comp x cc).congr_of_eventuallyEq ?_
      filter_upwards [cx.preimage_mem_nhds (dom _ hx')] with y hy
      exact ite_eq_left hy
    · have hz : c.pt x ∉ tsupport f := by
        intro hb
        obtain ⟨y, hy, eq⟩ := ts hb
        exact hx' (eq ▸ v.inv_maps (hs hy).1)
      exact contDiffAt_const.congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto cx)
  · intro q hq
    obtain ⟨y, hy, rfl⟩ := ts hq
    exact (hs hy).2
  · intro q
    unfold f
    split
    · exact (hb (mem_range_self _)).1
    · exact le_rfl
  · have ht := (v.cont _ hp).continuousAt (dom _ hp)
    have eg : 0 < g (a.coord p) := he.symm ▸ zero_lt_one
    filter_upwards [dom _ hp, (hg.continuous.continuousAt.comp ht).eventually
      (lt_mem_nhds eg)] with q hq hg
    exact (show f q = _ from ite_eq_left hq).symm ▸ hg

/-- Partition subordinate to a finite open cover. -/
public theorem partition (h : M.Closed) {ι : Type*} (s : Finset ι) {U : ι → Set M}
    (ho : ∀ i ∈ s, IsOpen (U i)) (hc : ∀ x : M, ∃ i ∈ s, x ∈ U i) :
    ∃ χ : ι → M → ℝ,
      (∀ i ∈ s, (∀ c ∈ M.charts, COn ⊤ (χ i ∘ c.pt) c.box) ∧
        tsupport (χ i) ⊆ U i ∧ ∀ x, 0 ≤ χ i x) ∧
      ∀ x, ∑ i ∈ s, χ i x = 1 := by
  classical
  choose i hi hxi using hc
  choose f hf hs hn hp using fun x => local_bump h x ((ho _ (hi x)).mem_nhds (hxi x))
  obtain ⟨t, -, ht⟩ := h.compact.elim_nhds_subcover (fun x => {z | 0 < f x z}) (fun x _ => hp x)
  let g j (x : M) := ∑ p ∈ t with i p = j, f p x
  let r (x : M) := ∑ j ∈ s, g j x
  have ng j x : 0 ≤ g j x := Finset.sum_nonneg fun _ _ => hn _ _
  have hr x : 0 < r x := by
    obtain ⟨p, hpt, hpx⟩ := mem_iUnion₂.mp (ht (a := x) (h.pts.symm ▸ mem_univ _))
    exact Finset.sum_pos' (fun _ _ => ng _ _) ⟨i p, hi _, Finset.sum_pos' (fun _ _ => hn _ _)
      ⟨p, Finset.mem_filter.mpr ⟨hpt, rfl⟩, hpx⟩⟩

  refine ⟨fun j x => g j x / r x, fun j _ => ⟨?_, ?_, fun x => div_nonneg (ng j x) (hr x).le⟩, ?_⟩
  · intro c hc x hx
    have cg k : CAt ⊤ (g k ∘ c.pt) x := ContDiffAt.sum fun p _ => hf p c hc x hx
    have cr : CAt ⊤ (r ∘ c.pt) x := ContDiffAt.sum fun k _ => cg k
    exact (cg j).div cr (hr _).ne'
  · intro x hx
    by_contra hx'
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    have ee : ∀ᶠ y in 𝓝 x, ∀ p ∈ t.filter (fun p => i p = j), f p y = 0 := by
      refine (eventually_all_finset _).mpr ?_
      intro p hp
      obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hp
      exact notMem_tsupport_iff_eventuallyEq.mp fun hh => hx' (hs p hh)
    filter_upwards [ee] with y hy
    exact div_eq_zero_iff.mpr (.inl (Finset.sum_eq_zero hy))
  · intro x
    rw [← Finset.sum_div]
    exact div_self (hr x).ne'

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Closed
