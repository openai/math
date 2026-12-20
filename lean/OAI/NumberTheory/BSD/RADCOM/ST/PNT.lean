module
public import OAI.NumberTheory.BSD.RADCOM.ST.LogDensity
import OAI.NumberTheory.BSD.RADCOM.ST.Vague
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM

open Real

/-- Weighted window measure on log frequency. -/
def raw (w : Nat.Primes → ℝ) (n : ℝ) : Measure ℝ :=
  Measure.sum fun p ↦ ENNReal.ofReal (w p) • Measure.dirac (logPrime p - n)

lemma raw_apply (w : Nat.Primes → ℝ) (n : ℝ) {s : Set ℝ} (hb : BddAbove s) :
    raw w n s = ∑ p ∈ logWindow n s, ENNReal.ofReal (w p) := by
  rw [raw, Measure.sum_apply_of_countable, tsum_eq_sum (s := logWindow n s)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [((mem_logWindow hb).mp hp)]
  · intro p hp
    rw [mem_logWindow hb] at hp
    simp [hp]

private instance (w : Nat.Primes → ℝ) (n : ℝ) : IsFiniteMeasureOnCompacts (raw w n) where
  lt_top_of_isCompact K hK := by
    rw [raw_apply _ _ hK.bddAbove]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

lemma raw_real {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p) (n : ℝ) {s : Set ℝ} (hb : BddAbove s) :
    (raw w n).real s = ∑ p ∈ logWindow n s, w p := by
  rw [Measure.real, raw_apply _ _ hb, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_ofReal (hw p)

def tilt (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (exp x))

private instance (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (tilt μ) :=
  VagueTendsto.finite_withDensity continuous_exp (fun _ ↦ (exp_pos _).le)

lemma tilt_raw (w : Nat.Primes → ℝ) (n : ℝ) :
    tilt (raw w n) = raw (fun p ↦ exp (logPrime p - n) * w p) n := by
  simp_rw [tilt, raw, withDensity_sum, withDensity_smul_measure, dirac_withDensity,
    smul_smul, ENNReal.ofReal_mul (exp_pos _).le, mul_comm (ENNReal.ofReal (exp _))]

lemma tilt_volume {a b : ℝ} (hab : a < b) :
    (tilt volume).real (Ioc a b) = exp b - exp a := by
  rw [← integral_exp, intervalIntegral.integral_of_le hab.le, Measure.real, tilt,
    withDensity_apply _ measurableSet_Ioc]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ (exp_pos x).le) continuous_exp.aestronglyMeasurable).symm

private instance : NullSingletonClass (tilt volume) where
  measure_singleton _ := withDensity_absolutelyContinuous _ _ (measure_singleton _)

lemma integral_tilt (μ : Measure ℝ) (f : ℝ → ℝ) :
    ∫ x, (exp x)⁻¹ * f x ∂tilt μ = ∫ x, f x ∂μ := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul
    continuous_exp.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul,
    mul_inv_cancel_left₀ (exp_pos _).ne']

/-- Sufficient criterion by exponential tilt. -/
public lemma logDensity_of_tilt {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun n ↦ ∑ p ∈ logWindow n (Ioc a b), exp (logPrime p - n) * w p)
        atTop (𝓝 (exp b - exp a))) :
    LogDensity w 1 := by
  have ht : VagueTendsto (fun n ↦ tilt (raw w n)) atTop (tilt volume) := by
    refine VagueTendsto.of_Ioc fun a b hab ↦ ?_
    simpa only [tilt_raw, raw_real (fun _ ↦ mul_nonneg (exp_pos _).le (hw _)) _ bddAbove_Ioc,
      tilt_volume hab] using h hab
  have hv : VagueTendsto (raw w) atTop volume := by
    intro f hc hs
    simpa only [integral_tilt] using
      ht (fun x ↦ (exp x)⁻¹ * f x) ((continuous_exp.inv₀ exp_ne_zero).mul hc) hs.mul_left
  intro s _ hb h0
  simpa only [raw_real hw _ hb.bddAbove, mul_one] using hv.real hb h0

open OAI.NumberTheory.RankCircuits.PNT in
/-- PNT in bounded log windows. -/
public lemma logDensity_pWeight : LogDensity pWeight 1 := by
  refine logDensity_of_tilt (fun p ↦ (pWeight_pos p).le) fun a b hab ↦ ?_
  refine (OAI.NumberTheory.RankCircuits.Zeta.basic.tendsto_add_sum hab.le).congr fun n ↦ ?_
  have he : primesOC (n+a) (n+b) = logWindow n (Ioc a b) := by
    ext p
    rw [mem_primesOC, mem_logWindow bddAbove_Ioc, mem_Ioc]
    change n+a < logPrime p ∧ logPrime p ≤ n+b ↔ _
    rw [lt_sub_iff_add_lt, sub_le_iff_le_add, add_comm a, add_comm b]
  rw [he, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change logPrime p / _ = _
  rw [exp_sub, exp_logPrime, pWeight]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  field_simp

end OAI.NumberTheory.BSD.RADCOM
