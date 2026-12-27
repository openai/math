module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.HBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

lemma setIntegral_Lam {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ r in s, f r ∂Lam) = ∫ r in s, f r / r^2 := by
  rw [Lam_real, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (by fun_prop) (by simp) _ hs]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

lemma Lam_Ioi_finite {a : ℝ} (ha : 0 < a) : Lam (Set.Ioi a) < ∞ :=
  Lam_finite (by simpa using Iic_mem_nhds ha)

lemma LamReal_Ioi {a : ℝ} (ha : 0 < a) : Lam.real (Set.Ioi a) = 1 / a := by
  calc
    _ = ∫ _ in Set.Ioi a, (1:ℝ) ∂Lam := by simp
    _ = ∫ r in Set.Ioi a, r ^ (-2:ℝ) := by
      rw [setIntegral_Lam measurableSet_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp
      rw [Real.rpow_neg (ha.trans hr).le, Real.rpow_two, one_div]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
      norm_num
      rw [Real.rpow_neg ha.le, Real.rpow_one]

lemma LamReal_Ioc {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    Lam.real (Set.Ioc a b) = 1 / a - 1 / b := by
  rw [← Set.Ioi_sdiff_Ioi, measureReal_sdiff (Set.Ioi_subset_Ioi h) measurableSet_Ioi
    (Lam_Ioi_finite ha).ne, LamReal_Ioi ha, LamReal_Ioi (ha.trans_le h)]

lemma Lam_integral_id {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    (∫ r in Set.Ioc a b, r ∂Lam) = Real.log (b / a) := by
  rw [setIntegral_Lam measurableSet_Ioc,
    ← integral_one_div_of_pos ha (ha.trans_le h), intervalIntegral.integral_of_le h]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp
  have hr := ha.trans hr.1
  field_simp

lemma Lam_integrableOn_Icc {a b : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Icc a b) Lam := by
  have fin : Lam (Set.Icc a b) < ∞ :=
    lt_of_le_of_lt (measure_mono (fun _ hx => (half_lt_self ha).trans_le hx.1))
      (Lam_Ioi_finite (half_pos ha))
  have := isFiniteMeasure_restrict.mpr fin.ne
  have h : IntegrableOn f (Set.Icc a b) (Lam.restrict (Set.Icc a b)) :=
    hf.continuousOn.integrableOn_Icc
  simpa [IntegrableOn, Measure.restrict_restrict] using h

namespace Band

variable (b : Band)

lemma lam_mass : Lam.real (Set.Ioc b.a b.b) = b.mass :=
  LamReal_Ioc b.pos b.lt.le

lemma lam_len : (∫ r in Set.Ioc b.a b.b, r ∂Lam) = b.len :=
  Lam_integral_id b.pos b.lt.le

lemma lam_int {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Ioc b.a b.b) Lam :=
  (Lam_integrableOn_Icc b.pos hf).mono_set Set.Ioc_subset_Icc_self

def spread (z : ℝ) := ∫ r in Set.Ioc b.a b.b, max (r-z) 0 ∂Lam

lemma spread_left {z} (hz : z ≤ b.a) : b.spread z = b.len - z * b.mass := by
  have e : b.spread z = ∫ r in Set.Ioc b.a b.b, r-z ∂Lam :=
    setIntegral_congr_fun measurableSet_Ioc fun _ hr => max_eq_left
      (sub_nonneg.mpr (hz.trans hr.1.le))
  rw [e, integral_sub (b.lam_int continuous_id') (b.lam_int continuous_const),
    b.lam_len, setIntegral_const, b.lam_mass, smul_eq_mul, mul_comm]

@[simp] lemma spread_zero : b.spread 0 = b.len := by simp [b.spread_left b.pos.le]

@[simp] lemma spread_a : b.spread b.a = b.len - b.a * b.mass := b.spread_left le_rfl

@[simp] lemma spread_b : b.spread b.b = 0 := by
  rw [← show (∫ _ in Set.Ioc b.a b.b, (0:ℝ) ∂Lam) = 0 by simp]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hr => max_eq_right (sub_nonpos.mpr hr.2)

end Band
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
