module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIAlg

/-!
# Flat wall response multiplier

Screen trace-free projection and the multiplier with radial factor
`(sqrt (minkSq p))^3` in the quartic calculation (cf. ADS qquartic).
For spacelike momenta this can be singular as one approaches the null cone;
off spacelike momenta `response` is defined as zero.

Also the polarization formula in a complex null basis, useful in
evaluating the projected wall pairing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix Plane
open scoped Matrix.Norms.Elementwise

/-- Screen metric (for non-null momentum). -/
def screen (p : V 3) : CM 3 :=
  ceta3 - (minkSq p : ℂ)⁻¹ • vecMulVec (vec p) (vec p)

/-- Trace-free screen projection (for non-null momentum). -/
def transverse (p : V 3) (a : CM 3) : CM 3 :=
  screen p * ceta3 * a * ceta3 * screen p - (dot (screen p) a / 2) • screen p

/-- Wall response multiplier. -/
def response (p : V 3) (a : CM 3) : CM 3 :=
  (Real.sqrt (minkSq p) : ℂ) ^ 3 • transverse p a

variable (p : V 3) (a b : CM 3) (c : ℂ)

theorem dot_transverse : dot a (transverse p b) = dot (transverse p a) b := by
  rw [transverse, transverse, dot_sub, sub_dot, dot_smul, smul_dot]
  congr 1
  · simp only [dot, tr, ← mul_assoc]
    rw [trace_mul_comm, ← mul_assoc, trace_mul_comm _ ceta3]
    simp only [← mul_assoc]
  · rw [dot_comm a (screen p)]
    ring

theorem dot_response : dot a (response p b) = dot (response p a) b := by
  rw [response, response, dot_smul, smul_dot, dot_transverse]

private theorem neg_minkSq : minkSq (-p) = minkSq p := by
  rw [minkSq, minkSq, (bil_mink.left _).map_neg, (bil_mink.right _).map_neg, neg_neg]

theorem screen_neg : screen (-p) = screen p := by
  rw [screen, lin_vec.map_neg, neg_vecMulVec, vecMulVec_neg, neg_neg, neg_minkSq]; rfl

theorem transverse_neg : transverse (-p) a = transverse p a := by
  rw [transverse, screen_neg]; rfl

theorem response_neg : response (-p) a = response p a := by
  rw [response, transverse_neg, neg_minkSq]; rfl

theorem transverse_add : transverse p (a + b) = transverse p a + transverse p b := by
  simp only [transverse, mul_add, add_mul, dot_add, add_div, add_smul]
  abel

theorem transverse_smul : transverse p (c • a) = c • transverse p a := by
  rw [transverse, transverse, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, dot_smul,
    mul_div_assoc, mul_smul, smul_sub]

@[simp] theorem transverse_zero : transverse p 0 = 0 := by simp [transverse]

theorem transverse_neg_right : transverse p (-a) = -transverse p a := by
  simpa using transverse_smul p a (-1)

theorem response_add : response p (a + b) = response p a + response p b := by
  rw [response, response, response, transverse_add, smul_add]

theorem response_smul : response p (c • a) = c • response p a := by
  rw [response, response, transverse_smul, smul_comm]

@[simp] theorem response_zero : response p 0 = 0 := by simp [response]

theorem response_neg_right : response p (-a) = -response p a := by
  rw [response, transverse_neg_right, smul_neg]
  rfl

/-! ## Polarized form -/

variable {p a} {z w : CV 3}

private theorem resolution (u v : Fin 3 → CV 3)
    (h : ∀ i j, cmink (v i) (u j) = if i = j then 1 else 0) :
    vecMulVec (u 0) (v 0) + vecMulVec (u 1) (v 1) + vecMulVec (u 2) (v 2) = ceta3 := by
  let A : CM 3 := of v
  let B : CM 3 := (of u)ᵀ
  have e : (A * ceta3) * B = 1 := by
    rw [mul_assoc]
    ext i j
    rw [one_apply]
    exact h i j
  have eb : B * A = ceta3 := by
    calc
      _ = B * A * (ceta3 * ceta3) := by rw [ceta3_mul_self, mul_one]
      _ = _ := by rw [← mul_assoc, mul_assoc B, mul_eq_one_comm.mp e, one_mul]
  rw [← eb]
  ext i j
  rw [mul_apply, Fin.sum_univ_three]
  rfl

theorem screen_polarized (hq : minkSq p ≠ 0)
    (hz : cmink (vec p) z = 0) (hw : cmink (vec p) w = 0)
    (hzz : cmink z z = 0) (hww : cmink w w = 0) (hzw : cmink z w ≠ 0) :
    screen p = (cmink z w)⁻¹ • (vecMulVec z w + vecMulVec w z) := by
  let u := ![vec p, z, w]
  let v := ![(minkSq p : ℂ)⁻¹ • vec p, (cmink z w)⁻¹ • w, (cmink z w)⁻¹ • z]
  have sm (c : ℂ) (x y : CV 3) : cmink (c • x) y = c * cmink x y :=
    smul_dotProduct _ _ _
  have hp : cmink (vec p) (vec p) = minkSq p := cmink_vec ..
  have h (i j : Fin 3) : cmink (v i) (u j) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [u, v, sm, hp, cmink_comm w z, cmink_comm z (vec p), cmink_comm w (vec p),
        hz, hw, hzz, hww, hzw, hq]
  rw [screen, ← resolution u v h]
  simp [u, v, vecMulVec_smul, smul_add, add_assoc]

private theorem dot_flip (ha : a.IsSymm) :
    dot (vecMulVec z w) a = dot (vecMulVec w z) a := by
  rw [dot, dot, tr, tr, ← trace_transpose]
  simp only [transpose_mul, transpose_vecMulVec, ha.eq, ceta3_transpose]
  rw [mul_assoc, trace_mul_comm a]
  simp only [mul_assoc]

private theorem pair_outer (r s t u : CV 3) (a : CM 3) :
    vecMulVec r s * ceta3 * a * ceta3 * vecMulVec t u =
      dot (vecMulVec t s) a • vecMulVec r u := by
  rw [dot_comm, dot_outer, cmink_comm]
  simp only [mul_assoc, mul_vecMulVec]
  rw [vecMulVec_mulVec, op_smul_eq_smul, smul_vecMulVec]
  rfl

theorem transverse_polarized (hq : minkSq p ≠ 0) (ha : a.IsSymm)
    (hz : cmink (vec p) z = 0) (hw : cmink (vec p) w = 0)
    (hzz : cmink z z = 0) (hww : cmink w w = 0) (hzw : cmink z w ≠ 0) :
    transverse p a = (cmink z w ^ 2)⁻¹ •
      (dot (vecMulVec w w) a • vecMulVec z z + dot (vecMulVec z z) a • vecMulVec w w) := by
  rw [transverse, screen_polarized hq hz hw hzz hww hzw,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    smul_dot, add_dot, ← inv_pow]
  simp only [add_mul, mul_add, pair_outer, dot_flip (z := z) (w := w) ha]
  module

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
