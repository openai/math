module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.Subdivisions

/-! Measurement and integration of cells. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c : Cell E}

theorem Cell.Λ_lt_top (hc : ¬c.IsCentral) : Λ E c < ∞ :=
  Measurements.Λ_lt_top (Cell.not_mem_closure hc)

theorem Λ_dilate (c : Cell E) {x : ℝ} (hx : x ≠ 0) :
    Λ E (c.dilate x) = ENNReal.ofReal (|x|⁻¹) * Λ E c := by
  have he : (c.dilate x : Set E) = (fun z => x⁻¹ • z) ⁻¹' (c : Set E) := rfl
  rw [he, ← Measure.map_apply (by fun_prop) c.measurableSet,
    map_smul_Λ (inv_ne_zero hx), Measure.smul_apply, abs_inv, smul_eq_mul]

namespace Cell.Subdivision

variable {ι : Type*} {s : Finset ι} {f : ι → Cell E} {μ : Measure E}

theorem ae_eq_iUnion (h : Subdivision s f c) :
    (c : Set E) =ᵐ[volume] ⋃ i ∈ s, (f i : Set E) := by
  filter_upwards [h.cover] with z hz
  refine propext ⟨fun hzc => ?_, fun hz' => ?_⟩
  · obtain ⟨i, hi, hzi⟩ := hz hzc
    exact mem_iUnion₂.mpr ⟨i, hi, hzi⟩
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz'
    exact h.le i hi hzi

theorem restrict_eq_sum (h : Subdivision s f c) (hμ : μ ≪ volume) :
    μ.restrict c = ∑ i ∈ s, μ.restrict (f i) := by
  have hd : (s : Set ι).PairwiseDisjoint (fun i => (f i : Set E)) :=
    fun _ hi _ hj hn => disjoint_coe.mpr (h.disjoint hi hj hn)
  rw [Measure.restrict_congr_set (h.ae_eq_iUnion.filter_mono hμ.ae_le),
    Measure.restrict_biUnion_finset hd (fun i => (f i).measurableSet),
    Measure.sum_fintype]
  exact s.sum_attach (fun i => μ.restrict (f i))

theorem measure_eq_sum (h : Subdivision s f c) (hμ : μ ≪ volume) :
    μ c = ∑ i ∈ s, μ (f i) := by
  rw [← Measure.restrict_apply_univ, h.restrict_eq_sum hμ, Measure.finsetSum_apply]
  simp only [Measure.restrict_apply_univ]

theorem lintegral_eq_sum (h : Subdivision s f c) (hμ : μ ≪ volume) (g : E → ℝ≥0∞) :
    ∫⁻ z in c, g z ∂μ = ∑ i ∈ s, ∫⁻ z in f i, g z ∂μ := by
  rw [h.restrict_eq_sum hμ, lintegral_finsetSum_measure]

theorem integral_eq_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : Subdivision s f c) (hμ : μ ≪ volume) {g : E → G} (hg : IntegrableOn g c μ) :
    ∫ z in c, g z ∂μ = ∑ i ∈ s, ∫ z in f i, g z ∂μ := by
  rw [h.restrict_eq_sum hμ]
  exact integral_finsetSum_measure (fun i hi => hg.mono_set (h.le i hi))

end Cell.Subdivision
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
