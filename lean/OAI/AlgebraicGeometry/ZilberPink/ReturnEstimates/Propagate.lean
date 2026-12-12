module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalParameters
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Convex.Topology

/-!
# Propagation of analytic identities on root charts

Adapted in particular from `IteratedPeriods.AlgebraicGraphFunctions`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Topology Filter Set

namespace Root

variable {ι : Type} [Fintype ι] (r : Root ι)
variable {s : Set (ι → ℂ)} {x y : ι → ℂ}

theorem connected_germ (hx : x ∈ r.base) (hs : s ∈ 𝓝[r.base] x) :
    connectedComponentIn s x ∈ 𝓝[r.base] x := by
  obtain ⟨g,h⟩ := r.exists_stem hx
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (show g ⁻¹' s ∈ 𝓝 (r.param x) from h.tendsto hs)
      h.analytic.eventually_continuousAt)
  have hp : IsPreconnected (g '' Metric.ball (r.param x) R) :=
    (convex_ball _ _).isPreconnected.image g
      (fun _ ht => (hb ht).2.continuousWithinAt)
  have sub := hp.subset_connectedComponentIn ⟨_,Metric.mem_ball_self hR,h.center⟩
    (image_subset_iff.mpr fun _ ht => (hb ht).1)
  filter_upwards [h.left, r.param_tendsto.eventually (Metric.ball_mem_nhds _ hR)]
    with y hy hm using sub ⟨_,hm,hy⟩

theorem component_germ (hx : x ∈ r.base) :
    connectedComponentIn r.base x ∈ 𝓝[r.base] x :=
  r.connected_germ hx self_mem_nhdsWithin

/-- Testing on the base germ via a stem. -/
theorem Stem.eventually_iff {r : Root ι} {g} (h : r.Stem x g)
    {p : (ι → ℂ) → Prop} :
    (∀ᶠ y in 𝓝[r.base] x, p y) ↔ ∀ᶠ t in 𝓝 (r.param x), p (g t) := by
  refine ⟨h.tendsto.eventually, fun ev => ?_⟩
  filter_upwards [h.left, r.param_tendsto.eventually ev] with y hy hp
  rwa [hy] at hp

theorem propagate_zero {f : (ι → ℂ) → ℂ}
    (hs : s ⊆ r.base) (hc : IsPreconnected s)
    (han : ∀ z ∈ s, ∀ {g}, r.Stem z g → AnalyticAt ℂ (f ∘ g) (r.param z))
    (hx : x ∈ s) (hzero : f =ᶠ[𝓝[r.base] x] 0) (hy : y ∈ s) :
    f =ᶠ[𝓝[r.base] y] 0 := by
  let P z := f =ᶠ[𝓝[r.base] z] 0
  suffices P x ↔ P y from this.mp hzero
  refine hc.induction₂ (fun z w => P z ↔ P w) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy
  intro z hz
  obtain ⟨g,h⟩ := r.exists_stem (hs hz)
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (han z hz h).eventually_analyticAt
  let B := Metric.ball (r.param z) R
  have an : AnalyticOnNhd ℂ (f ∘ g) B := fun _ ht => hb ht
  have test {w} (hw : r.Stem w g) (mem : r.param w ∈ B) :
      P w ↔ EqOn (f ∘ g) 0 B := by
    unfold P EventuallyEq
    rw [hw.eventually_iff]
    refine ⟨an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball ..).isPreconnected mem, fun he => ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds mem] with t ht using he ht
  refine Eventually.filter_mono (nhdsWithin_mono _ hs) ?_
  filter_upwards [h.eventually_stem, r.param_tendsto.eventually (Metric.ball_mem_nhds _ hR)]
    with w hw mem
  exact (test h (Metric.mem_ball_self hR)).trans (test hw mem).symm

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
