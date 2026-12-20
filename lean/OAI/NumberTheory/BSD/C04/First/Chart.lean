module
public import OAI.NumberTheory.BSD.C04.Col
public import OAI.NumberTheory.BSD.C04.Herm.Defs

/-!
# Rational positive charts

A chart presents a positive definite width in a rational column basis.
This file records the associated span computation and volume.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First
open scoped Matrix

/-- Row chart. `v i` (the ith column direction) goes in row `i` of our matrix. -/
structure Chart (ι : Type) [Fintype ι] [DecidableEq ι] where
  v : ι → Col ι
  a : ι → ℚ
  pos (i) : 0 < a i
  det_ne : (Matrix.of fun i j => v i j).det ≠ 0

namespace Chart
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Integer matrix of the chart. -/
def M (c : Chart ι) : Matrix ι ι ℤ := Matrix.of fun i j => c.v i j

/-- Auxiliary multiplicity. -/
def b (c : Chart ι) : ℕ := c.M.det.natAbs ^ 2

/-- Width of the chart. -/
def A (c : Chart ι) : Herm ι ℚ := ∑ i, c.a i • Herm.outer ((c.v i).vec ℚ)

/-- Rational version of `M`. -/
def Mq (c : Chart ι) : Matrix ι ι ℚ := Matrix.of fun i => (c.v i).vec ℚ

variable (c : Chart ι)

@[simp] theorem M_apply (i j : ι) : c.M i j = c.v i j := rfl

theorem Mq_apply (i j : ι) : c.Mq i j = (c.v i).vec ℚ j := rfl

theorem det_M_ne : c.M.det ≠ 0 := c.det_ne

theorem b_pos : 0 < c.b := pow_pos (Int.natAbs_pos.mpr c.det_M_ne) _

theorem det_Mq_eq : c.Mq.det = c.M.det :=
  ((Int.castRingHom ℚ).map_det c.M).symm

theorem det_Mq_ne : c.Mq.det ≠ 0 := by
  rw [c.det_Mq_eq]
  exact_mod_cast c.det_M_ne

theorem unit_Mq : IsUnit c.Mq :=
  (Matrix.isUnit_iff_isUnit_det _).mpr c.det_Mq_ne.isUnit

theorem cast_b : (c.b : ℚ) = c.Mq.det ^ 2 := by
  rw [b, c.det_Mq_eq, Nat.cast_pow]
  simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (Int.cast (R := ℚ)) (Int.natAbs_sq c.M.det)

theorem A_mat : c.A.mat = c.Mqᵀ * Matrix.diagonal c.a * c.Mq := by
  ext i j
  rw [A, Herm.mat_sum, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Mq_apply, Mq_apply,
    Herm.smul_apply, Herm.outer_apply, star_trivial, smul_eq_mul]
  ring

/-- Volume formula. -/
theorem vol : c.A.det = c.b * ∏ i, c.a i := by
  rw [Herm.det_eq, A_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_diagonal, cast_b]
  ring

theorem det_pos : 0 < c.A.det := by
  rw [vol]
  exact mul_pos (by exact_mod_cast c.b_pos) (Finset.prod_pos fun i _ => c.pos i)

theorem pd : c.A.PD := by
  have h : (Matrix.diagonal c.a).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_diagonal _, fun x hx => ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    have e (i) : x i * (c.a i * x i) = c.a i * x i ^ 2 := by ring
    simp_rw [e]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (c.pos i).le (sq_nonneg _)) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_univ _, mul_pos (c.pos i) (sq_pos_of_ne_zero hi)⟩
  rw [Herm.pd_iff, A_mat, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit c.unit_Mq)

/-- Dual Gram identity. -/
theorem gram_inv :
    Matrix.diagonal c.a * (c.Mq * (c.A⁻¹).mat * c.Mqᵀ) = 1 := by
  rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, ← mul_assoc, ← A_mat,
      Herm.mat_inv, Matrix.mul_nonsing_inv]
  rw [← Herm.det_eq]
  exact c.det_pos.ne'.isUnit

theorem gram_inv_apply (i j : ι) :
    c.a i * ((c.v i).vec ℚ ⬝ᵥ ((c.A⁻¹).mat *ᵥ (c.v j).vec ℚ)) =
      if i = j then 1 else 0 := by
  have h := congrArg (fun t => t i j) c.gram_inv
  rw [Matrix.diagonal_mul, mul_assoc, Matrix.one_apply] at h
  exact h

/-- Each column has span exactly its coefficient. -/
theorem span (i : ι) : c.A.span ((c.v i).vec ℚ) = c.a i := by
  rw [Herm.span, Herm.quad_eq, star_trivial]
  exact (eq_inv_of_mul_eq_one_left ((c.gram_inv_apply i i).trans (ite_eq_left rfl))).symm

omit [Fintype ι] in
theorem axis_M :
    (Matrix.of fun i j : ι => Col.axis i j) = 1 := by
  ext i j
  simp only [Matrix.of_apply, Col.axis_apply, Matrix.one_apply]
  simp only [eq_comm]

/-- Coordinate chart. -/
def diag (a : ι → ℚ) (ha : ∀ i, 0 < a i) : Chart ι where
  v := Col.axis
  a := a
  pos := ha
  det_ne := by rw [axis_M, Matrix.det_one]; exact one_ne_zero

variable (a : ι → ℚ) (ha : ∀ i, 0 < a i)

@[simp] theorem diag_v : (diag a ha).v = Col.axis := rfl

@[simp] theorem diag_a : (diag a ha).a = a := rfl

@[simp] theorem diag_M : (diag a ha).M = 1 := axis_M

@[simp] theorem diag_b : (diag a ha).b = 1 := by simp [b]

@[simp] theorem diag_Mq : (diag a ha).Mq = 1 := by
  ext i j
  simp only [Mq_apply, diag_v, Col.vec_apply, Col.axis_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

@[simp] theorem diag_A : (diag a ha).A = Herm.diag a := by
  apply Herm.mat_injective
  simp [A_mat]

end Chart
end OAI.NumberTheory.BSD.C04.First
