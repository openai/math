module

public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

/-!
# Right scalar multiplication on quaternionic columns
-/

@[expose] public section
noncomputable section

open scoped Quaternion Matrix RealInnerProductSpace

namespace OAI.NumberTheory.BSD

variable {ι κ : Type*}

namespace QCol

def mulRight (x : QCol ι) (q : ℍ) : QCol ι :=
  Matrix.of (fun i j => x i j * q)

variable (x y : QCol ι) (p q : ℍ)

@[simp] theorem mulRight_apply (i j) : x.mulRight q i j = x i j * q := rfl

@[simp] theorem mulRight_one : x.mulRight 1 = x :=
  Matrix.ext fun _ _ => mul_one _

@[simp] theorem mulRight_zero : x.mulRight 0 = 0 :=
  Matrix.ext fun _ _ => mul_zero _

@[simp] theorem zero_mulRight : mulRight (0 : QCol ι) q = 0 :=
  Matrix.ext fun _ _ => zero_mul _

theorem mulRight_mul : x.mulRight (p * q) = (x.mulRight p).mulRight q :=
  Matrix.ext fun _ _ => (mul_assoc ..).symm

theorem mulRight_add : x.mulRight (p + q) = x.mulRight p + x.mulRight q :=
  Matrix.ext fun _ _ => mul_add ..

theorem add_mulRight : mulRight (x + y) q = x.mulRight q + y.mulRight q :=
  Matrix.ext fun _ _ => add_mul ..

theorem mulRight_real (r : ℝ) : x.mulRight r = r • x := by
  ext i j : 1
  rw [mulRight_apply, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Matrix.smul_apply]

theorem smul_mulRight (r : ℝ) : mulRight (r • x) q = r • x.mulRight q :=
  Matrix.ext fun i j => smul_mul_assoc r (x i j) q

theorem mulRight_eq : x.mulRight q = x * (Matrix.of fun (_ _ : Unit) => q) := by
  ext i j : 1
  simp [Matrix.mul_apply]

theorem mul_mulRight [Fintype ι] (A : Matrix κ ι ℍ) :
    A * x.mulRight q = mulRight (A * x) q := by
  rw [mulRight_eq, mulRight_eq, Matrix.mul_assoc]

theorem submatrix_mulRight (f : κ → ι) :
    (x.mulRight q).submatrix f id = mulRight (x.submatrix f id) q := rfl

theorem fromRows_mulRight (y : QCol κ) :
    Matrix.fromRows (x.mulRight q) (y.mulRight q) = mulRight (Matrix.fromRows x y) q := by
  ext (i | i) j : 1 <;> rfl

@[fun_prop] theorem continuous_mulRight {X : Type*} [TopologicalSpace X]
    {f : X → QCol ι} {g : X → ℍ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => (f a).mulRight (g a)) :=
  continuous_matrix fun i j => (hf.matrix_elem i j).mul hg

end QCol

namespace QHerm

variable (x : QCol ι) (q : ℍ)

theorem rankOne_mulRight : rankOne (x.mulRight q) = (‖q‖ ^ 2 : ℝ) • rankOne x := by
  have h : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  apply QHerm.ext
  ext i j : 1
  simp only [rankOne_m, smul_m, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.conjTranspose_apply, QCol.mulRight_apply, star_mul]
  rw [mul_assoc, ← mul_assoc q, h, Quaternion.coe_mul_eq_smul, mul_smul_comm]

theorem eval_mulRight [Fintype ι] (A : QHerm ι) :
    A.eval (x.mulRight q) = ‖q‖ ^ 2 * A.eval x := by
  rw [← inner_rankOne, rankOne_mulRight, real_inner_smul_right, inner_rankOne]

end QHerm
end OAI.NumberTheory.BSD
