module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sector
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Working off sector boundaries -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Topology

namespace BSD.P4

lemma ae_off_boundary {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {s : Set X}
    {μ : Measure X} (h : μ (frontier s) = 0) :
    ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, y ∈ s ↔ x ∈ s := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx
  by_cases a : x ∈ s
  · filter_upwards [mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier a).mpr hx)]
    exact fun _ b => iff_of_true b a
  · rw [← frontier_compl s] at hx
    filter_upwards [mem_interior_iff_mem_nhds.mp
      ((mem_interior_iff_notMem_frontier (show x ∈ sᶜ from a)).mpr hx)]
    exact fun _ b => iff_of_false b a

namespace IsSector

variable {ι κ : Type*} [Fintype κ] {I : Finset ι} {s : Set (ι → ℝ)}

lemma measurableSet (hs : IsSector I s) : MeasurableSet s := by
  induction hs with
  | le _ _ _ =>
    exact measurableSet_le (by fun_prop) measurable_const
  | empty => exact .empty
  | inter _ _ ih kh => exact ih.inter kh
  | compl _ ih => exact ih.compl

lemma frontier_preimage (hs : IsSector I s) (f : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    volume (frontier (f ⁻¹' s)) = 0 := by
  induction hs with
  | @le i j _ _ a =>
    let eval : ι → ((ι → ℝ) →ₗ[ℝ] ℝ) := LinearMap.proj
    let g := (eval i - eval j).comp f
    exact (convex_halfSpace_le g.isLinear a).addHaar_frontier volume
  | empty => simp
  | inter _ _ ih kh =>
    exact measure_mono_null (frontier_inter_subset _ _) (measure_union_null
      (measure_mono_null Set.inter_subset_left ih)
      (measure_mono_null Set.inter_subset_right kh))
  | compl _ ih =>
    rw [Set.preimage_compl, frontier_compl]
    exact ih

/-- In any linear chart (including those lying in walls),
membership is locally constant off a null set. -/
lemma ae_decide (hs : IsSector I s) (f : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ∀ᵐ x ∂volume, ∀ᶠ y in 𝓝 x, f y ∈ s ↔ f x ∈ s :=
  ae_off_boundary (hs.frontier_preimage f)

end IsSector
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
