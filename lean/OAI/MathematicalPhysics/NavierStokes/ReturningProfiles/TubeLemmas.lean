module

public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Tube lemmas for parameterized evolutions
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Set Filter
open scoped Topology

/-- Uniform radius along a graph. -/
theorem tube {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Continuous f) {p : X → Y → Prop}
    (h : ∀ x, ∀ᶠ z in 𝓝 (x, f x), p z.1 z.2) :
    ∃ r > 0, ∀ x y, dist y (f x) < r → p x y := by
  have hset : {z | p z.1 z.2} ∈ 𝓝ˢ (range (fun x => (x, f x))) :=
    mem_nhdsSet_iff_forall.mpr (by rintro _ ⟨x, rfl⟩; exact h x)
  obtain ⟨r, hr, sub⟩ :=
    (Metric.mem_nhdsSet_iff (isCompact_range (continuous_id.prodMk hf))).mp hset
  refine ⟨r, hr, fun x y hy => sub (a := (x, y)) (Metric.mem_thickening_iff.mpr ?_)⟩
  exact ⟨_, mem_range_self x, by simpa [Prod.dist_eq]⟩

variable {X K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- From pointwise to uniform-in-the-parameter. -/
theorem tube_filter {P : X → K → Prop} {l : Filter X}
    (h : ∀ y, ∀ᶠ z : X × K in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ y, P x y := by
  have h' : ∀ᶠ z in l ×ˢ 𝓝ˢ (univ : Set K), P z.1 z.2 := by
    rw [isCompact_univ.prod_nhdsSet_eq_biSup]
    simpa [eventually_iSup] using h
  exact h'.curry.mono fun _ hx y => hx.self_of_nhdsSet y (mem_univ y)

variable [TopologicalSpace X]

theorem eventually_compact {x : X} {p : X → K → Prop}
    (h : ∀ k, ∀ᶠ z in 𝓝 (x, k), p z.1 z.2) :
    ∀ᶠ x' in 𝓝 x, ∀ k, p x' k :=
  tube_filter fun k => by rw [← nhds_prod_eq]; exact h k

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
