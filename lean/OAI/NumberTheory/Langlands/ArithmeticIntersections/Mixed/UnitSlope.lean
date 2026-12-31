module

import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.NumberTheory.Langlands.Score.UnitLevels
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.Probability.Langlands.ProbabilityDefs
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.MeasureTheory.Langlands.Tail
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform ramp velocity law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open MeasureTheory.Langlands Probability.Langlands

open _root_.MeasureTheory Set

/-- Velocity law of a stream with affine targets:
atoms of mass `a` at zero and `c` at one, plus uniform mass `b`. -/
def unitSlope (a b c : ℝ) : Measure ℝ :=
  a.toNNReal • Measure.dirac 0 +
    b.toNNReal • volume.restrict (Ioc 0 1) +
    c.toNNReal • Measure.dirac 1

instance (a b c : ℝ) : IsFiniteMeasure (unitSlope a b c) := by
  unfold unitSlope
  infer_instance

variable {a b c : ℝ}

/-- Ramp target velocity law calculation. -/
theorem unitSlope_law
    {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {f : ℝ → L}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : rk (⊤:L) = a + b + c)
    (anti : AntitoneOn f (Icc 0 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, rk (f t) = b * (1 - t) + c) :
    (Score.ofUnit f).law = unitSlope a b c := by
  have hu : Score.UnitLevels f := ⟨anti, (.congr (by fun_prop) hf)⟩
  apply measure_ext_of_real_Ioi
  intro x
  rw [Score.law_real_Ioi, unitSlope, measureReal_add_apply, measureReal_add_apply,
    measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    measureReal_restrict_apply measurableSet_Ioi, Real.coe_toNNReal _ ha,
    Real.coe_toNNReal _ hb, Real.coe_toNNReal _ hc,
    show Ioi x ∩ Ioc 0 1 = Ioc (max x 0) 1 by ext; simp [and_assoc]]
  have hs := Score.ofUnit_range f
  rcases lt_or_ge x 0 with hx|hx
  · have hx' := hx.trans zero_lt_one
    have e : (Score.ofUnit f).gt x = ⊤ :=
      top_unique ((hs.ge_eq_top le_rfl).ge.trans ((Score.ofUnit f).ge_le_gt hx))
    rw [e, hm, max_eq_right hx.le, Real.volume_real_Ioc_of_le zero_le_one]
    simp [measureReal_def, indicator, hx, hx']
  rw [max_eq_left hx]
  rcases lt_or_ge x 1 with h|h
  · rw [hu.gt ⟨hx,h⟩, hf x ⟨hx,h.le⟩, Real.volume_real_Ioc_of_le h.le]
    simp [measureReal_def, indicator, hx.not_gt, h]
  have e : (Score.ofUnit f).gt x = ⊥ :=
    ((Score.ofUnit f).gt_eq_bot x).mpr (hs.mono le_rfl h).2
  rw [e, Ioc_eq_empty_of_le h]
  simp [measureReal_def, indicator, hx.not_gt, h.not_gt]

theorem unitSlope_integral
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) :
    (∫ x, f x ∂(unitSlope a b c)) = a * f 0 + b * (∫ x in (0:ℝ)..1, f x) + c * f 1 := by
  have hi (x) : Integrable f (Measure.dirac x) := integrable_dirac (by finiteness)
  rw [unitSlope, integral_add_measure, integral_add_measure,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac, intervalIntegral.integral_of_le zero_le_one]
  · simp [NNReal.smul_def, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb,
      Real.coe_toNNReal _ hc]
  · exact (hi _).smul_measure_nnreal
  · exact hf.1.smul_measure_nnreal
  · exact (hi _).smul_measure_nnreal.add_measure hf.1.smul_measure_nnreal
  · exact (hi _).smul_measure_nnreal

private theorem hasDeriv_max_sq (u : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0)^2) (2 * max u 0) u := by
  have hl (hu : u ≤ 0) :
      HasDerivWithinAt (fun x : ℝ => (max x 0)^2) (2 * max u 0) (Iic 0) u := by
    rw [max_eq_right hu, mul_zero]
    exact (hasDerivAt_const u ((0:ℝ)^2)).hasDerivWithinAt.congr_of_mem
      (fun x hx => by rw [max_eq_right hx]) hu
  have hr (hu : 0 ≤ u) :
      HasDerivWithinAt (fun x : ℝ => (max x 0)^2) (2 * max u 0) (Ici 0) u := by
    rw [max_eq_left hu]
    have h : HasDerivAt (fun x => x^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
    exact h.hasDerivWithinAt.congr_of_mem (fun x hx => by rw [max_eq_left hx]) hu
  rcases lt_trichotomy u 0 with h|h|h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · simpa [Iic_union_Ici] using (hl h.le).union (hr h.ge)
  · exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

theorem unitSlope_call (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    callPayoff ((unitSlope a b c).map (t * ·)) (t-u) =
      a * max (u-t) 0 + b * (((max u 0)^2 - (max (u-t) 0)^2) / (2*t)) + c * max u 0 := by
  rw [callPayoff_map (by fun_prop), unitSlope_integral ha hb hc]
  · let g x := t*x - (t-u)
    have d x : HasDerivAt (fun x => (max (g x) 0)^2/(2*t)) (max (g x) 0) x := by
      have h : HasDerivAt g t x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).const_mul t).sub_const (t-u)
      have h := ((hasDeriv_max_sq (g x)).comp x h).div_const (2*t)
      rw [show 2 * max (g x) 0 * t / (2*t) = max (g x) 0 by field_simp] at h
      exact h
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun x _ => d x) (Continuous.intervalIntegrable (by unfold g; fun_prop) ..)
    rw [← sub_div] at e
    unfold g at e
    rw [e, mul_zero, mul_one, zero_sub, neg_sub, sub_sub_cancel]
  · exact Continuous.intervalIntegrable (by fun_prop) ..

/-- The excess rank above uniform (`a`) causes only quadratic error. -/
theorem unitSlope_call_le (ha : 0 ≤ a) (hb : 0 < b)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    callPayoff ((unitSlope a b 0).map (t * ·)) (t-u) ≤
      b/(2*t) * u^2 + t/(2*b) * a^2 := by
  rw [unitSlope_call ha hb.le le_rfl ht, zero_mul, add_zero]
  have hi : (max u 0)^2 ≤ u^2 := by
    rcases le_total u 0 with h|h
    · rw [max_eq_right h, sq, zero_mul]; exact sq_nonneg _
    · rw [max_eq_left h]
  generalize max (u-t) 0 = y
  generalize max u 0 = x at *
  field_simp
  linarith only [sq_nonneg (b*y - t*a), mul_le_mul_of_nonneg_left hi (sq_nonneg b)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
