module

public import OAI.Analysis.GenericTuples
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Polynomial

/-! # Local analytic equations and polynomial relations on chart domains -/

public section

namespace OAI.Analysis

open Set Filter Topology

variable {T : Type} [TopologicalSpace T]

/-- Local analytic pullback via a parameter meeting all neighborhoods
in a full neighborhood. -/
theorem mem_interior_of_local_analytic_equation {B : Type} [Fintype B] {z : B → ℂ}
    {s : Set T} {t : T} (q : (B → ℂ) → T)
    (hq : 𝓝 t = Filter.map q (𝓝 z)) (hc : ∀ᶠ y in 𝓝 z, ContinuousAt q y)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : (B → ℂ) → F} (hf : AnalyticAt ℂ f z)
    (he : ∀ᶠ y in 𝓝 z, q y ∈ s ↔ f y = 0)
    (h : t ∈ closure (interior s)) :
    t ∈ interior s := by
  obtain ⟨u, ⟨o, m, c⟩, g⟩ :=
    (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp
      (hc.and (hf.eventually_analyticAt.and he))
  have a : AnalyticOnNhd ℂ f u := fun _ hy => (g hy).2.1
  rw [mem_closure_iff_frequently, hq, frequently_map] at h
  obtain ⟨w, hsw, mw⟩ := (h.and_eventually (o.mem_nhds m)).exists
  have n : f =ᶠ[𝓝 w] 0 := by
    filter_upwards [(g mw).1 (mem_interior_iff_mem_nhds.mp hsw), o.mem_nhds mw] with y h my
    exact (g my).2.2.mp h
  rw [mem_interior_iff_mem_nhds, hq, mem_map]
  filter_upwards [o.mem_nhds m] with y my
  exact (g my).2.2.mpr (a.eqOn_zero_of_preconnected_of_eventuallyEq_zero c.isPreconnected mw n my)

section CoordinateSection

variable {B : Type} [Fintype B] {x : T → B → ℂ}

structure LocalCoordinateSection
    (x : T → B → ℂ) (t : T) (q : (B → ℂ) → T) : Prop where
  right : q ∘ x =ᶠ[𝓝 t] id
  cont : ∀ᶠ y in 𝓝 (x t), ContinuousAt q y
  an : AnalyticAt ℂ (x ∘ q) (x t)

namespace LocalCoordinateSection

variable {t : T} {q : (B → ℂ) → T}

theorem base (h : LocalCoordinateSection x t q) : q (x t) = t := h.right.self_of_nhds

theorem tendsto (h : LocalCoordinateSection x t q) : Tendsto q (𝓝 (x t)) (𝓝 t) :=
  by
    simpa only [ContinuousAt, h.base] using h.cont.self_of_nhds

theorem full (h : LocalCoordinateSection x t q) (hc : Continuous x) :
    𝓝 t = Filter.map q (𝓝 (x t)) := by
  refine le_antisymm ?_ h.tendsto
  have := Filter.map_mono (m := q) (hc.tendsto t)
  rwa [Filter.map_map, Filter.map_congr h.right, Filter.map_id] at this

open MvPolynomial

theorem dense_eventual_polynomial_vanishing (k : Type) [Field k] [Algebra k ℂ] [Countable k]
    (ties : ∀ t, ∃ q, LocalCoordinateSection x t q) (hc : Continuous x) :
    Dense {t | ∀ p : MvPolynomial B k, aeval (x t) p = 0 →
      ∀ᶠ y in 𝓝 t, aeval (x y) p = 0} := by
  rw [dense_iff_inter_open]
  rintro s o ⟨t, ht⟩
  obtain ⟨q, h⟩ := ties t
  obtain ⟨u, ⟨op, m, c⟩, hu⟩ :=
    (LocallyConnectedSpace.open_connected_basis (x t)).mem_iff.mp h.an.eventually_analyticAt
  have a : AnalyticOnNhd ℂ (x ∘ q) u := fun _ my => hu my
  have d := dense_of_mem_residual
    (eventually_aeval_zero_residual (k := k) op a.continuousOn)
  have e : ∀ᶠ z in 𝓝 t, z ∈ s ∧ ∀ᶠ y in 𝓝 z, x y ∈ u ∧ q (x y) = y :=
    (show ∀ᶠ z in 𝓝 t, z ∈ s from o.mem_nhds ht).and <|
      eventually_eventually_nhds.mpr <|
        (show ∀ᶠ y in 𝓝 t, x y ∈ u from hc.continuousAt (op.mem_nhds m)).and h.right
  obtain ⟨z, ez, vz, sq, good⟩ :=
    ((mem_closure_iff_frequently.mp (d (x t))).and_eventually
      ((show ∀ᶠ z in 𝓝 (x t), z ∈ u from op.mem_nhds m).and (h.tendsto.eventually e))).exists
  refine ⟨q z, sq, fun p hp => ?_⟩
  have ap : AnalyticOnNhd ℂ (fun y => aeval (x (q y)) p) u := fun y my =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (a y my)) p
  have r := ap.eqOn_zero_of_preconnected_of_eventuallyEq_zero c.isPreconnected vz (ez vz p hp)
  filter_upwards [good] with y gy
  simpa [gy.2] using r gy.1

end LocalCoordinateSection
end CoordinateSection

end OAI.Analysis
