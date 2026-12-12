module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockUnitaryFrames
import OAI.Analysis.GradedUnitaryMatrices

/-!
# Filtered basis change
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Coeff

open OAI.NumberTheory.Transcendence.IteratedPeriods KaehlerDifferential

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

lemma Good.shiftGE {V : Coeff H n} (h : V.Good) :
    ShiftGE V.grade V.grade (-1) V.omega :=
  fun _ _ w => h.griff _ _ (by omega)

variable (V : Coeff H n) (M : GL n H.A)

local notation "ml" => GeneralLinearGroup.map

def basisChange : Coeff H n :=
  { V with
    P := fun s => V.P s * ml (H.eval s) M
    J := ((((isUnit_transpose _).mpr M.isUnit).mul V.J.isUnit).mul M.isUnit).unit
    omega := FieldDifferentials.leftMulDifferentials (M⁻¹).val (FieldDifferentials.rightMulDifferentials V.omega M.val + M.val.map (D ℚ H.A)) }

lemma basisChange_toArithmeticSystem : (V.basisChange M).toArithmeticSystem = V.toArithmeticSystem := rfl
lemma basisChange_w : (V.basisChange M).w = V.w := rfl
lemma basisChange_grade : (V.basisChange M).grade = V.grade := rfl
lemma basisChange_B : (V.basisChange M).B = V.B := rfl
lemma basisChange_c : (V.basisChange M).c = V.c := rfl

lemma basisChange_P (s) : (V.basisChange M).P s = V.P s * ml (H.eval s) M := rfl

lemma basisChange_J : (V.basisChange M).J.val = M.valᵀ * V.J.val * M.val := rfl

lemma basisChange_omega : (V.basisChange M).omega =
    FieldDifferentials.leftMulDifferentials (M⁻¹).val (FieldDifferentials.rightMulDifferentials V.omega M.val + M.val.map (D ℚ H.A)) := rfl

lemma basisChange_conn {R : Type} [CommRing R] {x : H.A →+* R}
    (v : Ω[H.A⁄ℚ] →ₛₗ[x] R) :
    M.val.map x * (V.basisChange M).omega.map v =
      V.omega.map v * M.val.map x + (M.val.map (D ℚ H.A)).map v := by
  rw [basisChange_omega, Panel.map_lmul, Panel.map_add_forms, Panel.map_rmul,
    ← mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one, one_mul]
  · exact map_zero _
  · exact map_one _

variable {M}

lemma basisChange_flag (m : ShiftGE V.grade V.grade 0 M.val) (s) :
    (V.basisChange M).flag s = V.flag s := by
  rw [flag, flag, basisChange_grade, basisChange_P, Units.val_mul, push_mul,
    OAI.NumberTheory.Transcendence.IteratedPeriods.push_standardFiltration_of_shiftGE (ml (H.eval s) M).isUnit
      (m.map' (H.eval s) (map_zero _))]

variable {V}

lemma Sound.basisChange (h : V.Sound) (M : GL n H.A) :
    (V.basisChange M).Sound where
  P_eq s t e := by
    rw [basisChange_P, basisChange_P, h.P_eq s t e, mul_assoc,
      show H.eval s = H.eval t from congrArg Sol.toRingHom e]
    rfl
  pol s := by
    rw [basisChange_P, basisChange_J, basisChange_c, basisChange_B,
      Units.val_mul, transpose_mul, mul_assoc, mul_assoc,
      ← mul_assoc _ V.B.Q, ← mul_assoc _ (V.P s).val, h.pol, Matrix.map_mul, Matrix.map_mul,
      transpose_map, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc]
    rfl
  fits g i j := by
    have d : HasMatrixDerivAtZero (fun z => M.val.map (H.eval (g.pt z)))
        ((M.val.map (D ℚ H.A)).map g.hit) :=
      fun _ _ => g.der _
    change HasDerivAt _ (((V.P _).val * M.val.map (H.eval (g.pt 0)) *
      (V.basisChange M).omega.map g.hit) i j) (0:ℂ)
    rw [mul_assoc, basisChange_conn, mul_add, ← mul_assoc]
    exact ((h.aux_fits.jet g).mul d) i j

lemma Good.basisChange (h : V.Good) (m : ShiftGE V.grade V.grade 0 M.val) :
    (V.basisChange M).Good where
  P_eq := (h.sound.basisChange M).P_eq
  anti s := by rw [V.basisChange_flag m]; exact h.anti _
  sign := h.sign
  pol := (h.sound.basisChange M).pol
  integral := h.integral
  bettiIntegral := h.bettiIntegral
  fits := (h.sound.basisChange M).fits
  griff i j w := by
    rw [basisChange_grade] at w
    apply Plot.detect
    intro g
    have : ShiftGE V.grade V.grade (-1) ((V.basisChange M).omega.map g.hit) := by
      rw [basisChange_omega, Panel.map_lmul, Panel.map_add_forms, Panel.map_rmul]
      exact (m.inv.map' _ (map_zero _)).zero_mul
        (((h.shiftGE.map' _ (map_zero _)).mul_zero (m.map' _ (map_zero _))).add
          (((m.down (by decide : (-1:ℤ) ≤ 0)).map' _ (map_zero _)).map' _ (map_zero _)))
    exact this (i := i) (j := j) (by omega)
  moderate := by
    intro X _ _ _ x hc hs g hg
    exact (h.moderate x hc hs g hg).mul (hg.pair M)

end Coeff
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
