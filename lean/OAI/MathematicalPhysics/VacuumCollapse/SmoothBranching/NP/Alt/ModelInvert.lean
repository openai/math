module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Inversion chart algebra

Quadratic form Q and spacelike exterior inversion (`invert`) in the
model-at-spatial-infinity upgrade of the incoming realization; see Core.
Also records `pull_invert`: conformal factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped SmoothAt TangentTactic

open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {B : Mat 4 4} {z : V 4}

theorem Q_eq (z : V 4) : Q z = (rad (sp z) ^ 2 - (z 0) ^ 2) / 2 := by
  rw [Q, bil_eta, rad_sq]
  ring

theorem Q_pos : 0 < Q z ↔ |z 0| < rad (sp z) := by
  rw [Q_eq, div_pos_iff_of_pos_right (by norm_num), sub_pos, ←  sq_abs]
  exact sq_lt_sq₀ (abs_nonneg _) (rad_nonneg _)

theorem Q_smul (d : ℝ) (z : V 4) : Q (d • z) = d ^ 2 * Q z := by
  rw [Q, Q, bil_smul_smul, mul_div_assoc]

theorem Q_mulVec (hb : pull (eta 4) B = eta 4) (z : V 4) : Q (B *ᵥ z) = Q z := by
  rw [Q, Q, ← bil_pull, hb]

theorem cd_Q (z : V 4) : ContDiffAt ℝ ∞ Q z := by
  unfold Q bil
  smooth_at

theorem fderiv_Q (z v : V 4) : fderiv ℝ Q z v = bil (eta 4) z v := by
  unfold Q bil
  tangent_deriv
  rw [zero_mulVec, zero_add, ← bil, bil_comm (isSymm_eta 4), bil]
  ring

theorem pd_Q (i : Fin 4) (z : V 4) : pd i Q z = (eta 4 *ᵥ z) i := by
  rw [pd, fderiv_Q, bil_single_right, (isSymm_eta 4).eq]

theorem invert_one (z : V 4) : invert 1 z = (Q z)⁻¹ • z := by
  rw [invert, one_mulVec]

private theorem inv_sq_mul_self (x : ℝ) : x⁻¹ ^ 2 * x = x⁻¹ := by
  by_cases h : x = 0
  · rw [h, _root_.inv_zero, mul_zero]
  rw [sq, mul_assoc, inv_mul_cancel₀ h, mul_one]

theorem invert_smul (B : Mat 4 4) (d : ℝ) (z : V 4) :
    invert B (d • z) = d⁻¹ • invert B z := by
  rw [invert, invert, Q_smul, mulVec_smul, smul_smul, smul_smul,
    _root_.mul_inv_rev, mul_assoc, ← inv_pow, inv_sq_mul_self, mul_comm]

theorem invert_eq_mulVec (B : Mat 4 4) (z : V 4) :
    invert B z = B *ᵥ invert 1 z := by
  rw [invert_one, mulVec_smul, invert]

theorem invert_eq_one (hb : pull (eta 4) B = eta 4) (z : V 4) :
    invert B z = invert 1 (B *ᵥ z) := by
  rw [invert_one, Q_mulVec hb, invert]

theorem Q_invert (hb : pull (eta 4) B = eta 4) (z : V 4) :
    Q (invert B z) = (Q z)⁻¹ := by
  rw [invert, Q_smul, Q_mulVec hb, inv_sq_mul_self]

theorem invert_one_invol (hz : Q z ≠ 0) : invert 1 (invert 1 z) = z := by
  rw [invert_one, Q_invert (pull_one _), invert_one, inv_inv, smul_smul, mul_inv_cancel₀ hz, one_smul]

theorem cd_invert (B : Mat 4 4) (hz : Q z ≠ 0) : ContDiffAt ℝ ∞ (invert B) z := by
  unfold invert
  smooth_at
  · exact cd_Q _
  · exact hz

/-- Reflection in the tangent hyperplane to Q-level; identity on the null cone. -/
def reflection (z : V 4) : Mat 4 4 :=
  1 - (Q z)⁻¹ • vecMulVec z (eta 4 *ᵥ z)

theorem reflection_mulVec (z v : V 4) :
    reflection z *ᵥ v = v - (bil (eta 4) z v / Q z) • z := by
  rw [reflection, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    bil_eq_dot (isSymm_eta _), div_eq_inv_mul]

theorem reflection_neg (hz : Q z ≠ 0) : reflection z *ᵥ z = -z := by
  rw [reflection_mulVec, (div_eq_iff hz).mpr
    (show bil (eta 4) z z = 2 * Q z by rw [Q]; ring), two_smul, ← sub_sub, sub_self, zero_sub]

theorem reflection_mul_self (z : V 4) : reflection z * reflection z = 1 := by
  by_cases hz : Q z = 0
  · rw [reflection, hz, _root_.inv_zero, zero_smul, sub_zero, mul_one]
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, one_mulVec, reflection_mulVec z (Pi.single i 1), mulVec_sub,
    mulVec_smul, reflection_neg hz, smul_neg, reflection_mulVec, sub_neg_eq_add, sub_add_cancel]

theorem bil_reflection (z v w : V 4) :
    bil (eta 4) (reflection z *ᵥ v) w = bil (eta 4) v (reflection z *ᵥ w) := by
  rw [reflection_mulVec, reflection_mulVec, bil_sub_left, bil_sub_right,
    bil_smul_left, bil_smul_right, bil_comm (isSymm_eta _) z v]
  ring

theorem pull_reflection (z : V 4) : pull (eta 4) (reflection z) = eta 4 := by
  refine bil_ext fun v w => ?_
  rw [bil_pull, bil_reflection, mulVec_mulVec, reflection_mul_self, one_mulVec]

theorem jacmat_invert (B : Mat 4 4) (hz : Q z ≠ 0) :
    jacmat (invert B) z = (Q z)⁻¹ • (B * reflection z) := by
  apply ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : V 4) = v
  rw [jacmat_mulVec, smul_mulVec, ← mulVec_mulVec, reflection_mulVec,
    mulVec_sub, mulVec_smul, smul_sub, smul_smul]
  unfold invert
  tangent_deriv
  · rw [fderiv_Q, zero_mulVec, zero_add, div_eq_inv_mul, ← inv_pow, sq,
      neg_mul, neg_smul, mul_assoc, add_comm, sub_eq_add_neg]
  · exact (cd_Q _).differentiableAt (by decide)
  · exact hz

theorem pull_invert (hb : pull (eta 4) B = eta 4) (hz : Q z ≠ 0) :
    pull (eta 4) (jacmat (invert B) z) = (Q z)⁻¹ ^ 2 • eta 4 := by
  rw [jacmat_invert _ hz, pull_smul, pull_mul, hb, pull_reflection]

theorem det_jacmat_invert (hb : pull (eta 4) B = eta 4) (hz : Q z ≠ 0) :
    (jacmat (invert B) z).det ≠ 0 := by
  have : (pull (eta 4) (jacmat (invert B) z)).det ≠ 0 := by
    rw [pull_invert hb hz, det_smul]
    exact mul_ne_zero (pow_ne_zero _ <| pow_ne_zero _ <| inv_ne_zero hz) (lorentz_eta 4).det_ne
  exact (pull_det_ne_iff.mp this).2

theorem reflection_smul {d : ℝ} (hd : d ≠ 0) (z : V 4) :
    reflection (d • z) = reflection z := by
  apply ext_of_mulVec_single
  intro i
  rw [reflection_mulVec, reflection_mulVec, bil_smul_left, Q_smul, smul_smul,
    div_mul_eq_mul_div, mul_comm d, mul_assoc, ← sq, mul_comm _ (d ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hd)]

theorem jacmat_invert_smul (B : Mat 4 4) {d : ℝ} (hd : d ≠ 0) (hz : Q z ≠ 0) :
    jacmat (invert B) (d • z) = d⁻¹ ^ 2 • jacmat (invert B) z := by
  rw [jacmat_invert, jacmat_invert _ hz, reflection_smul hd, Q_smul, mul_inv, inv_pow, smul_smul]
  rw [Q_smul]
  exact mul_ne_zero (pow_ne_zero _ hd) hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt
