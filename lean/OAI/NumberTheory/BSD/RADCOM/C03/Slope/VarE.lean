module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Moment2
public import Mathlib.Data.EReal.Operations
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Variance for slope laws

`VarE` is the second central moment, total (not normalized).
For ease of arithmetic with energy it is an `EReal`.
It adds under convolution with mass factors, allowing infinity.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open scoped ENNReal

def VarE (a : SLaw) : EReal :=
  (a.shift (-(a.moment / a.mass))).moment2

variable {a b : SLaw}


theorem VarE_nonneg (a : SLaw) : 0 ≤ a.VarE :=
  EReal.coe_ennreal_nonneg _

theorem VarE_ne_top : a.VarE ≠ ⊤ ↔ a.Square := by
  simp [VarE, ← square_iff]

theorem VarE_eq_top (h : ¬a.Square) : a.VarE = ⊤ :=
  not_ne_iff.mp (fun e => h (VarE_ne_top.mp e))

theorem moment_mul_mass_div (a : SLaw) :
    a.moment = a.mass * (a.moment / a.mass) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [mul_div_cancel₀ _ (a.mass_pos.mpr ha).ne']

theorem VarE_eq_center {m : ℝ} (h : a.moment = a.mass * m) :
    a.VarE = (a.shift (-m)).moment2 := by
  by_cases ha : a = 0
  · simp [ha, VarE, shift]
  · have hm : a.moment / a.mass = m :=
      (div_eq_iff (a.mass_pos.mpr ha).ne').mpr (h.trans (mul_comm ..))
    rw [VarE, hm]

private theorem cast_moment2 (h : a.Square) : (a.moment2 : EReal) = a.ms := by
  rw [← ofReal_ms h, EReal.coe_ennreal_ofReal, max_eq_left a.ms_nonneg]

theorem VarE_eq_ms {m : ℝ} (h : a.moment = a.mass * m) (ha : a.Square) :
    a.VarE = ((a.ms - a.mass * m ^ 2 : ℝ) : EReal) := by
  rw [VarE_eq_center h, cast_moment2 (ha.shift _), ms_shift ha, h]
  exact congrArg _ (by ring)

theorem VarE_eq {m : ℝ} (h : a.moment = a.mass * m) :
    a.VarE = a.moment2 - ((a.mass * m ^ 2 : ℝ) : EReal) := by
  by_cases ha : a.Square
  · rw [VarE_eq_ms h ha, cast_moment2 ha, EReal.coe_sub]
  · have : (a.moment2 : EReal) = ⊤ :=
      EReal.coe_ennreal_eq_top_iff.mpr (not_ne_iff.mp (mt square_iff.mpr ha))
    rw [VarE_eq_top ha, this, EReal.top_sub_coe]

theorem VarE_eq_moment2 (h : a.moment = 0) : a.VarE = a.moment2 := by
  simp [VarE, h]

@[simp] theorem VarE_zero : VarE 0 = 0 := by simp [VarE]

@[simp] theorem VarE_one : VarE 1 = 0 := by simp [VarE]

@[simp] theorem VarE_shift (a : SLaw) (t : ℝ) : (a.shift t).VarE = a.VarE := by
  let m := a.moment / a.mass
  have hm : a.moment = a.mass * m := a.moment_mul_mass_div
  have : (a.shift t).moment = (a.shift t).mass * (m+t) := by
    rw [moment_shift, mass_shift, hm, mul_add]
  rw [VarE_eq_center this, VarE_eq_center hm, shift_shift,
    show t + -(m+t) = -m by ring]

@[simp] theorem VarE_dirac (t) : VarE (dirac t) = 0 := by
  simpa only [shift, one_mul, VarE_one] using VarE_shift 1 t


private theorem VarE_mul_infinite (ha : ¬a.Square) (hb : b ≠ 0) :
    (a*b).VarE = a.VarE * b.mass + a.mass * b.VarE := by
  have h : ¬(a*b).Square := fun e => ha (square_left_of_mul e hb)
  have hm : 0 < (b.mass : EReal) := by exact_mod_cast b.mass_pos.mpr hb
  have hn : 0 ≤ (a.mass : EReal) * b.VarE :=
    mul_nonneg (by exact_mod_cast a.mass_nonneg) b.VarE_nonneg
  rw [VarE_eq_top h, VarE_eq_top ha, EReal.top_mul_of_pos hm,
    EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (by simp) hn)]

theorem VarE_mul (a b : SLaw) :
    (a*b).VarE = a.VarE * b.mass + a.mass * b.VarE := by
  by_cases h0 : a = 0
  · simp [h0]
  by_cases h1 : b = 0
  · simp [h1]
  by_cases ha : ¬a.Square
  · exact VarE_mul_infinite ha h1
  by_cases hb : ¬b.Square
  · rw [mul_comm a, VarE_mul_infinite hb h0, add_comm,
      mul_comm _ a.VarE, mul_comm b.VarE]
  rw [not_not] at ha hb
  let m := a.moment / a.mass
  let n := b.moment / b.mass
  have hm : a.moment = a.mass * m := a.moment_mul_mass_div
  have hn : b.moment = b.mass * n := b.moment_mul_mass_div
  have : (a*b).moment = (a*b).mass * (m+n) := by
    rw [moment_mul, mass_mul, hm, hn]
    ring
  rw [VarE_eq_ms this (ha.mul hb), VarE_eq_ms hm ha, VarE_eq_ms hn hb,
    ms_mul ha hb, hm, hn, mass_mul]
  norm_cast
  ring

end OAI.NumberTheory.BSD.RADCOM.SLaw
