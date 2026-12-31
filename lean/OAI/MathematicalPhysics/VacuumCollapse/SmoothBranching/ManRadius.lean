module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Euclidean radius

For estimates using Euclidean balls to match the manuscript literally,
`rad x` is the Euclidean norm. This is distinct from `‖x‖`, the sup norm.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open scoped ContDiff

variable {n : ℕ}

def rad (x : V n) : ℝ := √(x ⬝ᵥ x)

lemma rad_nonneg (x : V n) : 0 ≤ rad x := Real.sqrt_nonneg _

lemma rad_sq (x : V n) : rad x ^ 2 = x ⬝ᵥ x := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma norm_le_rad (x : V n) : ‖x‖ ≤ rad x := by
  refine (pi_norm_le_iff_of_nonneg (rad_nonneg x)).mpr ?_
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs, sq]
  exact Finset.single_le_sum (f := fun i => x i * x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

lemma rad_le (x : V n) : rad x ≤ √n * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), rad_sq, dotProduct]
  have bound (i : Fin n) : x i * x i ≤ ‖x‖ ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _
  exact (Finset.sum_le_sum fun i _ => bound i).trans_eq (by simp)

lemma dotProduct_le (x y : V n) : x ⬝ᵥ y ≤ rad x * rad y := by
  simpa only [rad, dotProduct, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y

@[simp] lemma rad_neg (x : V n) : rad (-x) = rad x := by
  unfold rad
  rw [neg_dotProduct, dotProduct_neg, neg_neg]

lemma abs_dotProduct_le (x y : V n) : |x ⬝ᵥ y| ≤ rad x * rad y := by
  refine abs_le.mpr ⟨neg_le.mpr ?_, dotProduct_le x y⟩
  rw [← neg_dotProduct]
  exact (dotProduct_le (-x) y).trans_eq (by rw [rad_neg])

lemma rad_add_le (x y : V n) : rad (x + y) ≤ rad x + rad y := by
  refine le_of_sq_le_sq ?_ (add_nonneg (rad_nonneg _) (rad_nonneg _))
  rw [add_sq, rad_sq, rad_sq, rad_sq, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_comm y x, mul_assoc]
  linarith [dotProduct_le x y]

lemma rad_sub_le (x y : V n) : rad (x - y) ≤ rad x + rad y := by
  rw [sub_eq_add_neg]
  exact (rad_add_le x (-y)).trans_eq (by rw [rad_neg])

lemma rad_sub_comm (x y : V n) : rad (x - y) = rad (y - x) := by
  rw [← rad_neg, neg_sub]

lemma rad_sub_rad_le (x y : V n) : rad x - rad y ≤ rad (x - y) :=
  sub_le_iff_le_add.mpr (by simpa using rad_add_le (x - y) y)

lemma abs_rad_sub_rad_le (x y : V n) : |rad x - rad y| ≤ rad (x - y) := by
  refine abs_le.mpr ⟨neg_le.mpr ?_, rad_sub_rad_le x y⟩
  rw [neg_sub, rad_sub_comm]
  exact rad_sub_rad_le y x

lemma rad_smul (r : ℝ) (x : V n) : rad (r • x) = |r| * rad x := by
  unfold rad
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

@[simp] lemma rad_zero : rad (0 : V n) = 0 := by simp [rad]

@[simp] lemma rad_eq_zero {x : V n} : rad x = 0 ↔ x = 0 :=
  ⟨fun h => norm_le_zero_iff.mp ((norm_le_rad x).trans_eq h), by rintro rfl; exact rad_zero⟩

@[simp] lemma rad_pos_iff {x : V n} : 0 < rad x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (rad_nonneg x), ne_comm]
  exact rad_eq_zero.not

lemma rad_eq_one {x : V n} : rad x = 1 ↔ x ⬝ᵥ x = 1 := by
  constructor
  · intro h
    rw [← rad_sq, h, one_pow]
  · intro h
    unfold rad
    rw [h, Real.sqrt_one]

lemma contDiff_sq_rad {k : ℕ∞ω} : ContDiff ℝ k (fun x : V n => rad x ^ 2) := by
  simp_rw [rad_sq, dotProduct]
  fun_prop

lemma continuous_rad : Continuous (rad (n := n)) := by
  unfold rad
  simp_rw [← rad_sq]
  exact contDiff_sq_rad (k := 0) |>.continuous.sqrt

lemma contDiffAt_rad {k : ℕ∞ω} {x : V n} (hx : x ≠ 0) :
    ContDiffAt ℝ k rad x := by
  unfold rad
  simp_rw [← rad_sq]
  exact contDiff_sq_rad.contDiffAt.sqrt (pow_ne_zero _ (rad_eq_zero.not.mpr hx))

lemma isCompact_rad_le (r : ℝ) : IsCompact {x : V n | rad x ≤ r} :=
  (isCompact_closedBall (0 : V n) r).of_isClosed_subset
    (isClosed_le continuous_rad continuous_const)
    fun x hx => mem_closedBall_zero_iff.mpr ((norm_le_rad x).trans hx)

lemma isCompact_rad_eq (r : ℝ) : IsCompact {x : V n | rad x = r} :=
  (isCompact_rad_le r).of_isClosed_subset
    (isClosed_eq continuous_rad continuous_const)
    fun _ hx => le_of_eq hx

/-- Radial projection onto the Euclidean unit sphere; sends zero to zero. -/
def dir (x : V n) := (rad x)⁻¹ • x

lemma rad_dir {x : V n} (hx : x ≠ 0) : rad (dir x) = 1 := by
  have h := rad_pos_iff.mpr hx
  rw [dir, rad_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

@[simp] lemma rad_smul_dir (x : V n) : rad x • dir x = x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [dir, smul_smul, mul_inv_cancel₀ (rad_eq_zero.not.mpr hx), one_smul]

@[simp] lemma dir_zero : dir (0 : V n) = 0 := by simp [dir]

@[simp] lemma dir_eq_zero {x : V n} : dir x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← rad_smul_dir x, h, smul_zero], by rintro rfl; exact dir_zero⟩

@[simp] lemma dir_neg (x : V n) : dir (-x) = -(dir x) := by
  unfold dir
  rw [rad_neg, smul_neg]

lemma dir_smul {r : ℝ} (hr : 0 < r) (x : V n) : dir (r • x) = dir x := by
  unfold dir
  rw [rad_smul, abs_of_pos hr, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

lemma dir_eq {x : V n} (hx : rad x = 1) : dir x = x := by
  rw [dir, hx, inv_one, one_smul]

@[simp] lemma dir_dir (x : V n) : dir (dir x) = dir x := by
  by_cases hx : x = 0
  · simp [hx]
  exact dir_eq (rad_dir hx)

lemma contDiffAt_dir {k : ℕ∞ω} {x : V n} (hx : x ≠ 0) :
    ContDiffAt ℝ k dir x :=
  ((contDiffAt_rad hx).inv (rad_eq_zero.not.mpr hx)).smul contDiffAt_id

lemma fderiv_sq_rad (x v : V n) :
    fderiv ℝ (fun y => rad y ^ 2) x v = 2 * (x ⬝ᵥ v) := by
  simp_rw [rad_sq, dotProduct, ← sq]
  rw [fderiv_fun_sum (A := fun i (y : V n) => y i ^ 2) (by intros; fun_prop),
    sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change fderiv ℝ (fun y => (ContinuousLinearMap.proj i : V n →L[ℝ] ℝ) y ^ 2) x v = _
  rw [fderiv_fun_pow _ (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv,
    smul_apply]
  simp [mul_assoc]

lemma differentiableAt_rad {x : V n} (hx : x ≠ 0) :
    DifferentiableAt ℝ rad x :=
  (contDiffAt_rad hx).differentiableAt one_ne_zero

lemma differentiableAt_dir {x : V n} (hx : x ≠ 0) :
    DifferentiableAt ℝ dir x :=
  (contDiffAt_dir hx).differentiableAt one_ne_zero

lemma fderiv_rad {x : V n} (hx : x ≠ 0) (v : V n) :
    fderiv ℝ rad x v = dir x ⬝ᵥ v := by
  have h := fderiv_sq_rad x v
  rw [fderiv_fun_pow _ (differentiableAt_rad hx), smul_apply] at h
  simp [mul_assoc] at h
  rw [dir, smul_dotProduct, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (rad_eq_zero.not.mpr hx)]
  exact h

lemma fderiv_dir {x : V n} (hx : x ≠ 0) (v : V n) :
    fderiv ℝ dir x v = (rad x)⁻¹ • (v - (dir x ⬝ᵥ v) • dir x) := by
  have h : fderiv ℝ (fun x => rad x • dir x) x v = v := by simp
  rw [fderiv_fun_smul (differentiableAt_rad hx) (differentiableAt_dir hx),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, fderiv_rad hx] at h
  rw [← eq_sub_iff_add_eq.mpr h, smul_smul, inv_mul_cancel₀ (rad_eq_zero.not.mpr hx), one_smul]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
