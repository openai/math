module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.Overlap
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import all OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.AnalyticDetection

/-!
# Continuation via path on smooth base

Use the persistence lemma in `*Arithmetic estimates*`'s PeriodDetection.Depth.
The retract provides the local parametrization.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Period Groups PeriodBounds Matrix
open Filter _root_.Topology

variable {i : FI} (X : AffineSystem i)

open PeriodDetection.Depth

variable {X} (h : X.Good)

include h in
lemma persist (f : (i → ℂ) → ℂ)
    (hf : ∀ x ∈ X.base, ∃ g, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[X.base] x] f)
    (a) (ha : a ∈ X.base) (za : ∀ᶠ y in 𝓝[X.base] a, f y = 0)
    (b) (hb : b ∈ X.base) : f b = 0 := by
  have u : PropagatesAlongPaths X.base (fun x => f x = 0) := by
    intro x hx z
    obtain ⟨g,ag,e⟩ := hf x hx
    obtain ⟨j,hj⟩ := h.cover x hx
    obtain ⟨c,aq,s⟩ := patch_focus h hj
    let q := focus (X.U j) c
    have qx : q x = x := s.self_of_nhds.2 hj
    have t : Tendsto q (𝓝 x) (𝓝[X.base] x) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa only [ContinuousAt,qx] using (show ContinuousAt q x from aq.continuousAt),
        s.mono fun _ hy => h.subset_base _ hy.1⟩
    have eq : 𝓝[X.base] x = Filter.map q (𝓝 x) := by
      refine le_antisymm ?_ t
      intro W hW
      filter_upwards [mem_nhdsWithin_of_mem_nhds s,patch_nhds h hj,
        mem_nhdsWithin_of_mem_nhds (show q ⁻¹' W ∈ 𝓝 x from hW)] with y s hj hy
      rw [← s.2 hj]; exact hy
    exact through_zero eq (aq.eventually_analyticAt.mono fun _ h => h.continuousAt) z
      (ag.comp_of_eq aq qx) ((t.eventually e).mono fun _ e => (congrArg (· = 0) e.symm).to_iff)
  have k : IsPathConnected X.base := isPathConnected_range X.continuous_coords
  exact (u.persist (k.joinedIn a ha b hb) za).self_of_nhdsWithin hb

end OAI.AlgebraicGeometry.ZilberPink.Listing
