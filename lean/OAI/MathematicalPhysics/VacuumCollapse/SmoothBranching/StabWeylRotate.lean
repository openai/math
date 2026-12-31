module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FrameRates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotation and message rate

`Frame.Rates.msg` is the leading TT transport matrix in the aligned,
density-normalized frame (V.F2).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {k : ℕ∞ω}

namespace Rotate

def J : Mat 2 2 := !![0, -1; 1, 0]

def R (x : ℝ) : Mat 2 2 := Real.cos x • 1 + Real.sin x • J

@[simp] theorem J00 : J 0 0 = 0 := rfl
@[simp] theorem J01 : J 0 1 = -1 := rfl
@[simp] theorem J10 : J 1 0 = 1 := rfl
@[simp] theorem J11 : J 1 1 = 0 := rfl

@[simp] theorem J_mul_J : J * J = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem J_transpose : Jᵀ = -J := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem J_det : J.det = 1 := by simp [Matrix.det_fin_two]

@[simp] theorem J_inv : J⁻¹ = -J := Matrix.inv_eq_right_inv (by simp)

@[simp] theorem R_zero : R 0 = 1 := by simp [R]

variable (x y : ℝ)

@[simp] theorem R00 : R x 0 0 = Real.cos x := by simp [R]
@[simp] theorem R01 : R x 0 1 = -Real.sin x := by simp [R]
@[simp] theorem R10 : R x 1 0 = Real.sin x := by simp [R]
@[simp] theorem R11 : R x 1 1 = Real.cos x := by simp [R]

theorem R_add : R (x + y) = R x * R y := by
  simp only [R, Real.cos_add, Real.sin_add, sub_smul, add_smul, add_mul, mul_add,
    Matrix.smul_mul]
  simp only [Matrix.mul_smul, one_mul, mul_one, J_mul_J, smul_neg, ← mul_smul]
  abel

@[simp] theorem R_transpose : (R x)ᵀ = R (-x) := by simp [R]

@[simp] theorem R_mul_neg : R x * R (-x) = 1 := by rw [← R_add]; simp
@[simp] theorem R_neg_mul : R (-x) * R x = 1 := by rw [← R_add]; simp

@[simp] theorem R_det : (R x).det = 1 := by
  simpa [Matrix.det_fin_two, sq] using Real.cos_sq_add_sin_sq x

@[simp] theorem R_inv : (R x)⁻¹ = R (-x) := Matrix.inv_eq_right_inv (R_mul_neg x)

theorem R_mul_J : R x * J = J * R x := by
  simp [R, add_mul, mul_add]

theorem norm_R_le : ‖R x‖ ≤ 1 := by
  refine Matrix.norm_le_iff (by norm_num) |>.mpr fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]

theorem contDiff_R : ContDiff ℝ k R :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem hasDerivAt_R : HasDerivAt R (J * R x) x := by
  unfold R
  rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, J_mul_J, mul_one, smul_neg, ← neg_smul, add_comm]
  exact ((Real.hasDerivAt_cos x).smul_const _).add ((Real.hasDerivAt_sin x).smul_const _)

end Rotate

namespace Frame.Rates
open Rotate

variable (r : Rates)

def drift := 1 - (r.b 0 + r.b 1) / 2

def U : Mat 2 2 := r.drift • 1 + (2 * r.ω) • J

def rot (t : ℝ) := R (2 * r.ω * t)

def msg (t : ℝ) := Real.exp (r.drift * t) • r.rot t

theorem Valid.κ_mul_m' {a} {r : Rates} (h : r.Valid a) : r.κ * r.m = r.drift := h.κ_mul_m

@[simp] theorem rot_zero : r.rot 0 = 1 := by simp [rot]

@[simp] theorem msg_zero : r.msg 0 = 1 := by simp [msg]

variable (s t : ℝ)

theorem rot_add : r.rot (s + t) = r.rot s * r.rot t := by simp [rot, mul_add, R_add]

theorem msg_add : r.msg (s + t) = r.msg s * r.msg t := by
  rw [msg, msg, msg, mul_add, Real.exp_add, rot_add, Matrix.smul_mul, Matrix.mul_smul, mul_smul]

@[simp] theorem rot_mul_neg : r.rot t * r.rot (-t) = 1 := by rw [← rot_add]; simp
@[simp] theorem rot_neg_mul : r.rot (-t) * r.rot t = 1 := by rw [← rot_add]; simp
@[simp] theorem msg_mul_neg : r.msg t * r.msg (-t) = 1 := by rw [← msg_add]; simp
@[simp] theorem msg_neg_mul : r.msg (-t) * r.msg t = 1 := by rw [← msg_add]; simp

@[simp] theorem rot_inv : (r.rot t)⁻¹ = r.rot (-t) := Matrix.inv_eq_right_inv (rot_mul_neg ..)
@[simp] theorem msg_inv : (r.msg t)⁻¹ = r.msg (-t) := Matrix.inv_eq_right_inv (msg_mul_neg ..)

@[simp] theorem rot_transpose : (r.rot t)ᵀ = r.rot (-t) := by simp [rot]

@[simp] theorem rot_det : (r.rot t).det = 1 := R_det _

theorem rot_mul_J : r.rot t * J = J * r.rot t := R_mul_J _

theorem rot_mul_U : r.rot t * r.U = r.U * r.rot t := by
  simp [U, mul_add, add_mul, rot_mul_J]

theorem msg_mul_U : r.msg t * r.U = r.U * r.msg t := by
  simp [msg, rot_mul_U]

theorem norm_rot_le : ‖r.rot t‖ ≤ 1 := norm_R_le _

theorem norm_msg_le : ‖r.msg t‖ ≤ Real.exp (r.drift * t) := by
  rw [msg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_rot_le ..)

theorem hasDerivAt_rot :
    HasDerivAt r.rot ((2 * r.ω) • (J * r.rot t)) t :=
  (hasDerivAt_R _).scomp t (by simpa using (hasDerivAt_id' t).const_mul (2 * r.ω))

theorem hasDerivAt_msg : HasDerivAt r.msg (r.U * r.msg t) t := by
  have e := (((hasDerivAt_id' t).const_mul r.drift).exp).smul (r.hasDerivAt_rot t)
  unfold U msg
  rw [Matrix.mul_smul, add_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul, smul_add, add_comm,
     ← mul_smul (Real.exp _) r.drift]
  simp only [mul_one] at e
  exact e

theorem contDiff_drift : ContDiff ℝ k drift :=
  contDiff_const.sub (((contDiff_pi.mp contDiff_b _).add
    (contDiff_pi.mp contDiff_b _)).div_const _)

theorem contDiff_U : ContDiff ℝ k U :=
  (contDiff_drift.smul contDiff_const).add ((contDiff_const.mul contDiff_ω).smul contDiff_const)

theorem contDiff_rot : ContDiff ℝ k (fun z : Rates × ℝ => z.1.rot z.2) :=
  contDiff_R.comp ((contDiff_const.mul (contDiff_ω.comp contDiff_fst)).mul contDiff_snd)

theorem contDiff_msg : ContDiff ℝ k (fun z : Rates × ℝ => z.1.msg z.2) :=
  ((contDiff_drift.comp contDiff_fst).mul contDiff_snd).exp.smul contDiff_rot

end Frame.Rates

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
