module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Pairing
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Dual
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.PairedFrames
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison

/-!
# Dual polarized coefficient systems
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Coeff

open Groups

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

variable (V : Coeff H n)

def dual : Coeff H n where
  P s := glDual (V.P s)
  toArithmeticSystem := V.toArithmeticSystem.dual
  w := -V.w
  grade := -V.grade
  B := V.B.dual
  J := glDual V.J
  c := V.c⁻¹
  omega := -V.omegaᵀ

lemma dual_P (s) : V.dual.P s = glDual (V.P s) := rfl
lemma dual_toArithmeticSystem : V.dual.toArithmeticSystem = V.toArithmeticSystem.dual := rfl
lemma dual_w : V.dual.w = -V.w := rfl
lemma dual_grade : V.dual.grade = -V.grade := rfl
lemma dual_B : V.dual.B = V.B.dual := rfl
lemma dual_J : V.dual.J = glDual V.J := rfl
lemma dual_c : V.dual.c = V.c⁻¹ := rfl
lemma dual_omega : V.dual.omega = -V.omegaᵀ := rfl
lemma dual_B_Q : V.dual.B.Q = V.B.Q⁻¹ᵀ := rfl
lemma dual_B_L : V.dual.B.L = V.B.L := rfl

lemma dual_flag (s) : V.dual.flag s = FlagGeneration.dualF (V.flag s) :=
  (FlagGeneration.dual_framed (V.P s) V.grade).symm

private lemma scale (A : Matrix n n ℂ) (ha : IsUnit A) (c : ℂ) (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ :=
  Matrix.inv_smul' A (Units.mk0 _ hc) ((Matrix.isUnit_iff_isUnit_det _).mp ha)

variable {V}

lemma Good.dual (h : V.Good) : V.dual.Good where
  P_eq := h.aux.dual.P_eq
  anti s := by rw [dual_flag]; exact (h.anti s).dual
  sign := by
    rw [dual_B_Q, dual_w]
    apply transpose_injective
    rw [transpose_smul, transpose_transpose, transpose_transpose, transpose_nonsing_inv,
      h.sign, scale _ V.B.isUnit _ (zpow_ne_zero _ (by norm_num)), _root_.zpow_neg]
  pol s := by
    let J := GeneralLinearGroup.map (H.eval s) V.J
    have o : (V.P s).valᵀ * V.B.Q * (V.P s).val = V.c.val • J.val := h.pol _
    have t := congrArg (fun M => M⁻¹ᵀ) o
    rw [scale _ J.isUnit _ V.c.ne_zero, transpose_smul, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      transpose_mul, transpose_mul, ← transpose_nonsing_inv] at t
    have e : V.dual.J.val.map (H.eval s) = (glDual J).val :=
      congrArg Units.val (map_glDual ..)
    rw [e, dual_P, dual_B_Q, dual_c, Units.val_inv_eq_inv_val,
      glDual_val, glDual_val, GeneralLinearGroup.coe_inv, GeneralLinearGroup.coe_inv]
    exact t
  integral := Tool.dual.integral h.integral h.integral
  bettiIntegral := Tool.dual.betti h.bettiIntegral h.bettiIntegral
  fits := h.aux_fits.dual
  griff i j w := by
    change -V.grade i < -V.grade j - 1 at w
    change -V.omega j i = 0
    rw [h.griff _ _ (by omega), neg_zero]
  moderate := by
    intro X _ _ _ x hc hs g hg
    obtain ⟨p,q⟩ := h.moderate x hc hs g hg
    exact ⟨fun i j => q j i, fun i j => p j i⟩

end Coeff
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
