module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

/-! Lower integrals under dilation and uniform Riemann sums. -/

@[expose] public section

noncomputable section

namespace OAI.MeasureTheory.Langlands.Mesh

open _root_.MeasureTheory Set Filter Topology
open scoped ENNReal

theorem lintegral_dilate {f : ℝ → ℝ≥0∞} (hf : Measurable f) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, f x = ∫⁻ x, ENNReal.ofReal t * f (t * x) := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_map hf
    (show Measurable (fun x => t * x) by fun_prop)]
  nth_rw 1 [← Real.smul_map_volume_mul_left ht.ne']
  rw [abs_of_pos ht, lintegral_smul_measure]
  rfl

/-- Round down to mesh of width `t`. -/
def lower (t x : ℝ) := ⌊x / t⌋ * t

@[fun_prop] theorem measurable_lower (t : ℝ) : Measurable (lower t) :=
  (measurable_of_countable (f := fun i : ℤ => (i : ℝ) * t)).comp
    (Int.measurable_floor.comp (measurable_id.div_const t))

theorem bounds {t : ℝ} (ht : 0 < t) (x : ℝ) :
    x - t ≤ lower t x ∧ lower t x ≤ x := by
  refine ⟨sub_le_iff_le_add.mpr ?_, (le_div_iff₀ ht).mp (Int.floor_le _)⟩
  simpa [lower, add_mul] using (div_le_iff₀ ht).mp (Int.lt_floor_add_one (x / t)).le

theorem tendsto_lower (x : ℝ) : Tendsto (fun t => lower t x) (𝓝[>] 0) (𝓝 x) := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
    (h.mono fun _ ht => (bounds ht x).1) (h.mono fun _ ht => (bounds ht x).2)
  have k : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).sub k

theorem lintegral_lower {f : ℝ → ℝ≥0∞} (hf : Measurable f) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, f (lower t x) = ∑' n : ℤ, ENNReal.ofReal t * f (n * t) := by
  have e : (volume : Measure ℝ).map Int.floor = Measure.count := by
    refine Measure.ext_of_singleton (fun n => ?_)
    rw [Measure.map_apply Int.measurable_floor (measurableSet_singleton _)]
    simp [Int.preimage_floor_singleton]
  rw [← lintegral_count, ← e, lintegral_map (by fun_prop) Int.measurable_floor]
  rw [lintegral_dilate (f := fun x => f (lower t x)) (by fun_prop) ht]
  simp [lower, ht.ne']

/-- Uniform Riemann sums for continuous compactly supported functions
(positive part, as a lower integral). -/
theorem riemann_lintegral {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t : ℝ => ∑' n : ℤ, ENNReal.ofReal t * ENNReal.ofReal (f (n * t)))
      (𝓝[>] 0) (𝓝 (∫⁻ x, ENNReal.ofReal (f x))) := by
  obtain ⟨C, hC⟩ := hf.bddAbove_range_of_hasCompactSupport hc
  let K := (fun p : ℝ × ℝ => p.1 + p.2) '' (tsupport f ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    ((show IsCompact _ from hc).prod isCompact_Icc).image (by fun_prop)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply Tendsto.congr' (pos.mono fun t ht =>
    lintegral_lower (f := fun x => ENNReal.ofReal (f x)) (by fun_prop) ht)
  apply tendsto_lintegral_filter_of_dominated_convergence
    (K.indicator fun _ => ENNReal.ofReal C)
  · exact Eventually.of_forall fun _ => by fun_prop
  · filter_upwards [pos, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht ht1
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (hC (mem_range_self _))
    · have : lower t x ∉ tsupport f := by
        intro hl
        have hb := bounds ht x
        have hu : x - lower t x ≤ t := sub_le_comm.mpr hb.1
        exact hx ⟨(_, x - lower t x), ⟨hl, sub_nonneg.mpr hb.2, hu.trans ht1.le⟩,
          add_sub_cancel ..⟩
      simp [image_eq_zero_of_notMem_tsupport this]
  · rw [lintegral_indicator hK.measurableSet, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  · exact Eventually.of_forall fun x =>
      ENNReal.tendsto_ofReal (hf.continuousAt.tendsto.comp (tendsto_lower x))

end OAI.MeasureTheory.Langlands.Mesh
