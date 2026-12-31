module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SlopeMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Aperture bound for leakage

In the positive horizontal half-plane we use a pair of reciprocal and
slope coordinates, reducing the necessary estimates to affine trapezoids.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
open Real (sqrt exp log)


lemma inverse_coord : Measure.map (fun x => x⁻¹) volume = Λ ℝ := by
  let E : Set ℝ := {0}ᶜ
  have he : (fun x => x⁻¹) '' E = E := by
    ext x
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact inv_ne_zero hx
    · intro hx
      exact ⟨_,inv_ne_zero hx,inv_inv x⟩
  have re : volume.restrict E = volume :=
    Measure.restrict_eq_self_of_ae_mem (by simp [E, ae_iff])
  refine (Measure.ext_iff_lintegral _).mpr fun f hf => ?_
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := E) (by measurability)
    (f := fun x => x⁻¹) (f' := fun x => -(x ^ 2)⁻¹)
    (fun x hx => (hasDerivAt_inv hx).hasDerivWithinAt)
    inv_injective.injOn (fun x => f x⁻¹)
  rw [he, re] at h
  rw [Λ_real, lintegral_map hf (by fun_prop), h,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp [one_div, Pi.mul_apply]

def rays (q : ℝ × ℝ) : Plane := ⟨q.2⁻¹, q.1 * q.2⁻¹⟩

@[local fun_prop] private lemma mk_meas {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => Complex.mk (f x) (g x)) := by
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

lemma rays_coord : Measure.map rays (slopeMeasure.prod volume) = Λ Plane := by
  rw [← map_slopeMeasure_prod_Λ_swap, ← inverse_coord]
  conv_rhs => rw [← Measure.map_id (μ := slopeMeasure)]
  rw [Measure.map_prod_map _ _ measurable_id (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma slope_interval {a b : ℝ} :
    slopeMeasure (Icc a b) ≤ ENNReal.ofReal ((b - a)/2) := by
  rw [slopeMeasure, withDensity_apply _ measurableSet_Icc]
  have le (x : ℝ) : 1 / (2 * sqrt (1+x^2) ^ 3) ≤ 1 / 2 := by
    have : 1 ≤ sqrt (1+x^2) := Real.one_le_sqrt.mpr (by nlinarith)
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ (n := 3) this]
  apply (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le x)).trans_eq
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  ring_nf

/-- Assume r>0, x=1/r in [l,h], u ∈ [−m*(r-d),p*(r-d)]. -/
lemma aperture {S : Set Plane} (m p d : ℝ) {l h : ℝ} (hl : l ≤ h)
    (span : ∀ x ∈ Icc l h, 0 ≤ (m+p)*(1-d*x))
    (hs : ∀ q ∈ S, 0 < q.re ∧ q.re⁻¹ ∈ Icc l h ∧
      q.im ∈ Icc (-m*(q.re-d)) (p*(q.re-d))) :
    Λ Plane S ≤ ENNReal.ofReal ((m+p)/2 * (h-l) * (1-d*((l+h)/2))) := by
  let T : Set Plane := {q | 0 < q.re ∧ q.re⁻¹ ∈ Icc l h ∧
      q.im ∈ Icc (-m*(q.re-d)) (p*(q.re-d))}
  have tm : MeasurableSet T := by
    simp only [T, mem_Icc, ofPred_and]
    measurability
  have hr : Measurable rays := by unfold rays; fun_prop
  apply (measure_mono (show S ⊆ T from fun q hq => hs q hq)).trans
  rw [← rays_coord, Measure.map_apply hr tm, Measure.prod_apply_symm (tm.preimage hr)]
  let f (x : ℝ) := (m+p)/2 * (1-d*x)
  have fc : Continuous f := by unfold f; fun_prop
  have fn (x : ℝ) (hx : x ∈ Icc l h) : 0 ≤ f x := by
    unfold f; linarith [span x hx]
  have slice (x : ℝ) (t) (hq : rays (t,x) ∈ T) :
      x ∈ Icc l h ∧ t ∈ Icc (-m*(1-d*x)) (p*(1-d*x)) := by
    obtain ⟨ha,hb,hc⟩ := hq
    dsimp [rays] at *
    have hx := inv_pos.mp ha
    refine ⟨by simpa using hb, ?_, ?_⟩
    · apply (mul_le_mul_iff_left₀ ha).mp
      convert hc.1 using 1
      field_simp
    · apply (mul_le_mul_iff_left₀ ha).mp
      convert hc.2 using 1
      field_simp
  calc
    _ ≤ ∫⁻ x, (Icc l h).indicator (fun x => ENNReal.ofReal (f x)) x := by
      apply lintegral_mono fun x => ?_
      by_cases hx : x ∈ Icc l h
      · rw [indicator_of_mem hx]
        apply (measure_mono (t := Icc (-m*(1-d*x)) (p*(1-d*x))) (fun t ht => (slice x t ht).2)).trans
        exact slope_interval.trans_eq (by unfold f; congr 1; ring)
      · rw [indicator_of_notMem hx, ← measure_empty (μ := slopeMeasure)]
        exact measure_mono fun t ht => (hx (slice x t ht).1).elim
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc,
        ← ofReal_integral_eq_lintegral_ofReal fc.integrableOn_Icc
          ((ae_restrict_mem measurableSet_Icc).mono fn),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl]
      unfold f
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (by simp) ((show Continuous (fun x => d*x) by fun_prop).intervalIntegrable ..),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      congr 1; ring

lemma aperture_box {S : Set Plane} {m p a b : ℝ} (h : 0 ≤ m+p)
    (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ q ∈ S, q.re ∈ Icc a b ∧ q.im ∈ Icc (-m*q.re) (p*q.re)) :
    Λ Plane S ≤ ENNReal.ofReal ((m+p)/2 * (a⁻¹-b⁻¹)) := by
  have hh (q) (hq : q ∈ S) : 0 < q.re := ha.trans_le (hs q hq).1.1
  simpa using aperture m p 0 (inv_anti₀ ha hab)
    (fun _ _ => by simpa) (S := S) fun q hq => by
      rw [sub_zero]
      exact ⟨hh q hq, ⟨inv_anti₀ (hh q hq) (hs q hq).1.2,
        inv_anti₀ ha (hs q hq).1.1⟩, (hs q hq).2⟩

lemma aperture_cut {S : Set Plane} {m p d l : ℝ} (h : 0 ≤ m+p)
    (hd : 0 < d) (hl : l ≤ d⁻¹)
    (hs : ∀ q ∈ S, d ≤ q.re ∧ l ≤ q.re⁻¹ ∧ q.im ∈ Icc (-m*(q.re-d)) (p*(q.re-d))) :
    Λ Plane S ≤ ENNReal.ofReal (((m+p)/2) / (2*d) * (1-d*l)^2) := by
  apply (aperture m p d hl ?_ ?_).trans_eq
  · congr 1
    field_simp
    ring
  · intro x hx
    apply mul_nonneg h (sub_nonneg.mpr _)
    simpa [hd.ne'] using mul_le_mul_of_nonneg_left hx.2 hd.le
  · intro q hq
    obtain ⟨ha,hb,hc⟩ := hs q hq
    exact ⟨hd.trans_le ha, ⟨hb, inv_anti₀ hd ha⟩, hc⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
