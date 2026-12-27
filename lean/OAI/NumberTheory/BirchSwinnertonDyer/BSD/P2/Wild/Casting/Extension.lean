module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Defs
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Extending consistent masses via RMK
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise


open scoped CompactlySupported

lemma extension {X ι : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι} [l.NeBot]
    {μ : ι → Measure X} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hm : ∀ i, μ i univ = c) :
    ∃ π : Measure X, ∀ s, IsCompact s → IsClopen s → ∀ b, (∀ᶠ i in l, μ i s = b) → π s = b := by
  have hi (i) : IsFiniteMeasure (μ i) := ⟨by rw [hm]; exact hc.lt_top⟩
  let u := Ultrafilter.of l
  have hex (f : C_c(X,ℝ)) : ∃ r, Tendsto (fun i => ∫ x, f x ∂μ i) u (𝓝 r) := by
    obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    obtain ⟨r,_,hr⟩ := (isCompact_closedBall 0 (M * c.toReal)).ultrafilter_le_nhds'
      (u.map (fun i => ∫ x, f x ∂μ i)) (show ∀ᶠ i in u, ∫ x, f x ∂μ i ∈ _ from
        Eventually.of_forall fun i => by
          rw [Metric.mem_closedBall, dist_zero_right, ← hm i]
          exact norm_integral_le_of_norm_le_const (.of_forall hM))
    exact ⟨r,hr⟩
  choose a ha using hex
  let b : C_c(X,ℝ) →ₗ[ℝ] ℝ := {
    toFun := a
    map_add' := fun f g => tendsto_nhds_unique (ha _) (by
      simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply,
        integral_add f.integrable g.integrable]
      exact (ha f).add (ha g))
    map_smul' := fun r f => tendsto_nhds_unique (ha _) (by
      simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, integral_smul]
      exact (ha f).const_smul _)
  }
  let P : C_c(X,ℝ) →ₚ[ℝ] ℝ := .mk₀ b (fun f hf =>
    ge_of_tendsto (ha f) (.of_forall fun _ => integral_nonneg hf))
  refine ⟨RealRMK.rieszMeasure P, ?_⟩
  intro s hs hso d hd
  let f : C_c(X,ℝ) := ⟨⟨s.indicator fun _ => 1, hso.continuous_indicator continuous_const⟩,
    .of_support_subset_isCompact hs support_indicator_subset⟩
  have eq (ν : Measure X) : ∫ x, f x ∂ν = (ν s).toReal := by
    simp [f, integral_indicator hso.isClosed.measurableSet, Measure.real]
  obtain ⟨i,hi⟩ := hd.exists
  rw [← ENNReal.toReal_eq_toReal_iff' (hs.measure_ne_top) (hi ▸ measure_ne_top _ _),
    ← eq, RealRMK.integral_rieszMeasure]
  refine tendsto_nhds_unique (ha f) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hd.filter_mono (Ultrafilter.of_le l)] with i hi
  rw [eq, hi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
