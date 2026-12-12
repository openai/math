module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockUnitaryFrames
import OAI.Analysis.GradedUnitaryMatrices

/-!
# The Tate twist by one
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Coeff

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n] (V : Coeff H n)

def plus : Coeff H n :=
  { V with
    w := V.w - 2
    grade := fun i => V.grade i - 1
    B := V.B.twist 1
    P := fun s => tatePeriodUnit⁻¹ • V.P s
    c := -(tatePeriodUnit⁻¹ ^ 2 * V.c)
    toArithmeticSystem := {
      shift := V.shift
      tr := fun s t r => scalarPadic n (H.chi 2 r) * V.tr s t r
      continuous_tr := fun s t =>
        (continuous_scalarPadic.comp (H.chi_cont 2)).mul (V.continuous_tr s t)
      tr_sail := fun _ _ _ => by rw [V.tr_sail, Hall.chi_sail, map_one, one_mul]
      tr_dock := fun _ _ _ => by rw [Hall.chi_dock, map_one, one_mul, V.tr_dock]
      tr_trans := fun s t q r p => by
        have c : scalarPadic n (H.chi 2 r) * V.tr t q p = V.tr t q p * scalarPadic n (H.chi 2 r) := by
          apply Units.ext
          rw [Units.val_mul, Units.val_mul, scalarPadic_val,
            Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
        rw [V.tr_trans s t, Hall.chi_trans, map_mul, mul_assoc, ← mul_assoc _ (V.tr t q p), c,
          mul_assoc, ← mul_assoc]
    }
  }

lemma plus_tr (s t r) : V.plus.tr s t r = scalarPadic n (H.chi 2 r) * V.tr s t r := rfl
lemma plus_shift : V.plus.shift = V.shift := rfl
lemma plus_w : V.plus.w = V.w - 2 := rfl
lemma plus_grade : V.plus.grade = fun i => V.grade i - 1 := rfl
lemma plus_B : V.plus.B = V.B.twist 1 := rfl
lemma plus_B_L : V.plus.B.L = V.B.L + 1 := rfl
lemma plus_B_Q : V.plus.B.Q = -V.B.Q := by
  change ((-1 : ℝ) ^ (1 : ℤ)) • _ = _
  simp
lemma plus_P (s) : V.plus.P s = tatePeriodUnit⁻¹ • V.P s := rfl
lemma plus_P_val (s) : (V.plus.P s).val = tatePeriod⁻¹ • (V.P s).val := rfl
lemma plus_c : V.plus.c = -(tatePeriodUnit⁻¹ ^ 2 * V.c) := rfl
lemma plus_J : V.plus.J = V.J := rfl
lemma plus_omega : V.plus.omega = V.omega := rfl

lemma plus_tr_val (s t r) :
    (V.plus.tr s t r).val =
      algebraMap ℤ_[2] ℚ_[2] (H.chi 2 r).val • (V.tr s t r).val := by
  rw [plus_tr, Units.val_mul, scalarPadic_val, Matrix.smul_mul, one_mul]

lemma plus_flag (s) : V.plus.flag s = fun p => V.flag s (p + 1) := by
  have e : OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration V.plus.grade = fun p => OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration V.grade (p + 1) := by
    funext p
    ext
    simp only [OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.mem_standardFiltration, plus_grade, sub_lt_iff_lt_add]
  have u : IsUnit (tatePeriod⁻¹ • (1 : Matrix n n ℂ)) :=
    (tatePeriodUnit⁻¹ • (1 : GL n ℂ)).isUnit
  rw [flag, plus_P_val, show tatePeriod⁻¹ • (V.P s).val =
    (V.P s).val * (tatePeriod⁻¹ • 1) by rw [Matrix.mul_smul, mul_one], push_mul,
    OAI.NumberTheory.Transcendence.IteratedPeriods.push_standardFiltration_of_shiftGE u (ShiftGE.one.smul _), e]
  rfl

variable {V}

lemma Good.plus (h : V.Good) : V.plus.Good where
  P_eq s t e := by
    apply Units.ext
    rw [Units.val_mul, plus_P_val, plus_P_val, plus_shift, h.P_eq s t e, Units.val_mul, Matrix.mul_smul]
  anti s := by
    rw [plus_flag, plus_B, plus_w]
    simpa only [mul_one] using (h.anti s).twist 1
  sign := by
    rw [plus_B_Q, plus_w, transpose_neg, h.sign, zpow_sub₀ (by simp : (-1:ℂ) ≠ 0), smul_neg]
    norm_num
  pol s := by
    rw [plus_P_val, plus_B_Q, plus_c, plus_J, transpose_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, mul_neg, neg_mul, h.pol]
    change _ = -(tatePeriod⁻¹ ^ 2 * V.c.val) • _
    rw [neg_smul, sq, mul_smul, mul_smul, smul_neg, smul_neg]
  integral s t r := by
    obtain ⟨X,e⟩ := h.integral s t r
    exact ⟨GeneralLinearGroup.scalar n (H.chi 2 r) * X, by rw [map_mul, e]; rfl⟩
  bettiIntegral := h.bettiIntegral
  fits g i j := by
    rw [plus_P_val, plus_omega, Matrix.smul_mul]
    exact (h.fits g i j).const_mul _
  griff i j w := by
    simp only [plus_grade] at w
    exact h.griff i j (by omega)
  moderate := by
    intro X _ _ _ x hc hs g hg
    obtain ⟨p,q⟩ := h.moderate x hc hs g hg
    exact ⟨fun i j => (Growth.const tatePeriod⁻¹).mul (p i j),
      fun i j => (Growth.const tatePeriod).mul (q i j)⟩

end Coeff
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
