module
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

/-!
## Realification of quaternionic matrices

Use coordinates from `OAI.NumberTheory.BSD.qb`, the ordered standard orthonormal basis.
Columns `QCol ι` correspond via `QCol.realEquiv` to real vectors indexed by
`ι × Fin 4`, with dot product. A quaternionic matrix acts by multiplication
on quaternionic columns; this corresponds to the `mulVec` action of its
`qreal`. Compatibility with multiplication, adjoint, trace and inner product.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

variable {ι κ η : Type*}

namespace OAI.NumberTheory.BSD.QCol

def realEquiv : QCol ι ≃ₗ[ℝ] (ι × Fin 4 → ℝ) where
  toFun x p := ⟪qb p.2, x p.1 ()⟫
  invFun y := ofFun fun i => ∑ j, y (i, j) • qb j
  left_inv x := Matrix.ext fun i _ => qb.sum_repr' _
  right_inv y := funext fun (i, j) => by
    simp [inner_sum, real_inner_smul_right, qb.inner_eq_ite]
  map_add' _ _ := funext fun _ => inner_add_right ..
  map_smul' _ _ := funext fun _ => real_inner_smul_right ..

theorem realEquiv_apply (x : QCol ι) (p) :
    realEquiv x p = ⟪qb p.2, x p.1 ()⟫ := rfl

theorem realEquiv_symm_apply (y : ι × Fin 4 → ℝ) (i u) :
    realEquiv.symm y i u = ∑ j, y (i, j) • qb j := rfl

theorem dotProduct_realEquiv [Fintype ι] (x y : QCol ι) :
    realEquiv x ⬝ᵥ realEquiv y = ⟪x, y⟫ := by
  simp only [dotProduct, Fintype.sum_prod_type, realEquiv_apply, Matrix.frobenius_inner,
    Fintype.sum_unique]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [real_inner_comm (x i ())]
  exact qb.sum_inner_mul_inner _ _

end OAI.NumberTheory.BSD.QCol

namespace Matrix
open OAI.NumberTheory.BSD

theorem qreal_apply (A : Matrix ι κ ℍ) (p q) :
    A.qreal p q = ⟪qb p.2, A p.1 q.1 * qb q.2⟫ := rfl

theorem qreal_add (A B : Matrix ι κ ℍ) : (A + B).qreal = A.qreal + B.qreal := by
  ext; simp [qreal_apply, add_mul, inner_add_right]

theorem qreal_smul (r : ℝ) (A : Matrix ι κ ℍ) : (r • A).qreal = r • A.qreal := by
  ext; simp [qreal_apply, real_inner_smul_right]

def qrealLinear : Matrix ι κ ℍ →ₗ[ℝ] Matrix (ι × Fin 4) (κ × Fin 4) ℝ where
  toFun := qreal
  map_add' := qreal_add
  map_smul' := qreal_smul

@[simp] theorem qrealLinear_apply (A : Matrix ι κ ℍ) : qrealLinear A = A.qreal := rfl
@[simp] theorem qreal_zero : (0 : Matrix ι κ ℍ).qreal = 0 := map_zero qrealLinear
theorem qreal_sub (A B : Matrix ι κ ℍ) : (A - B).qreal = A.qreal - B.qreal :=
  map_sub qrealLinear A B

@[fun_prop] theorem continuous_qreal : Continuous (qreal (ι := ι) (κ := κ)) :=
  continuous_matrix fun p q =>
    continuous_const.inner ((continuous_id.matrix_elem p.1 q.1).mul continuous_const)

theorem qreal_submatrix {ν : Type*} (A : Matrix ι κ ℍ) (f : η → ι) (g : ν → κ) :
    (A.submatrix f g).qreal = A.qreal.submatrix (Prod.map f id) (Prod.map g id) := rfl

theorem qreal_diagonal [DecidableEq ι] (d : ι → ℝ) :
    (QHerm.diagonal d).m.qreal = diagonal (d ∘ Prod.fst) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  by_cases h : i = j
  · subst j
    simp [qreal_apply, Quaternion.coe_mul_eq_smul, real_inner_smul_right,
      qb.inner_eq_ite, diagonal_apply]
  · simp [qreal_apply, h]

@[simp] theorem qreal_one [DecidableEq ι] : (1 : Matrix ι ι ℍ).qreal = 1 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  by_cases h : i = j
  · subst j; simp [qreal_apply, qb.inner_eq_ite, one_apply]
  · simp [qreal_apply, h]

private theorem coord_adjoint (x a y : ℍ) :
    ⟪x, a * y⟫ = ⟪star a * x, y⟫ := by
  rw [qinner_mul_left, star_star]

private theorem coord_mul (x a y : ℍ) :
    ⟪x, a * y⟫ = ∑ k, ⟪x, a * qb k⟫ * ⟪qb k, y⟫ := by
  simp only [coord_adjoint x a, qb.sum_inner_mul_inner]

theorem qreal_conjTranspose (A : Matrix ι κ ℍ) : Aᴴ.qreal = A.qrealᵀ := by
  ext p q
  rw [qreal_apply, conjTranspose_apply, coord_adjoint, star_star, real_inner_comm, transpose_apply,
    qreal_apply]

theorem qreal_mul [Fintype κ] (A : Matrix ι κ ℍ) (B : Matrix κ η ℍ) :
    (A * B).qreal = A.qreal * B.qreal := by
  ext p q
  simp only [mul_apply, qreal_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact coord_mul _ _ _

theorem trace_qreal [Fintype ι] (A : Matrix ι ι ℍ) :
    A.qreal.trace = 4 * A.qtr := by
  have h (x : ℍ) (i) : ⟪qb i, x * qb i⟫ = x.re := by
    rw [real_inner_comm, Quaternion.inner_def, mul_assoc, qb_mul_star_qb, mul_one]
  rw [qtr_sum_diag, Finset.mul_sum, trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [qreal_apply, h]

private theorem inner_eq_trace_mul_transpose [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    ⟪A, B⟫ = (A * Bᵀ).trace := by
  simp [frobenius_inner, trace, mul_apply, mul_comm]

theorem inner_qreal [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℍ) :
    ⟪A.qreal, B.qreal⟫ = 4 * ⟪A, B⟫ := by
  rw [inner_eq_trace_mul_transpose, ← qreal_conjTranspose, ← qreal_mul, trace_qreal, inner_eq_qtr]

theorem norm_qreal [Fintype ι] [Fintype κ] (A : Matrix ι κ ℍ) :
    ‖A.qreal‖ = 2 * ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * ‖A‖),
    mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_qreal]
  norm_num

end Matrix

namespace OAI.NumberTheory.BSD

namespace QCol

theorem realEquiv_mul [Fintype κ] (A : Matrix ι κ ℍ) (x : QCol κ) :
    realEquiv (A * x) = A.qreal *ᵥ realEquiv x := by
  ext p
  simp only [realEquiv_apply, Matrix.mul_apply, inner_sum, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.qreal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Matrix.coord_mul _ _ _

end QCol

namespace QHerm

theorem qreal_isSymm (A : QHerm ι) : A.m.qreal.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.qreal_conjTranspose, herm]

variable [Fintype ι]

theorem eval_eq_real (A : QHerm ι) (x : QCol ι) :
    A.eval x = QCol.realEquiv x ⬝ᵥ (A.m.qreal *ᵥ QCol.realEquiv x) := by
  rw [← QCol.realEquiv_mul, QCol.dotProduct_realEquiv, eval]

theorem inner_eq_trace_qreal (A B : QHerm ι) :
    ⟪A, B⟫ = (A.m.qreal * B.m.qreal).trace / 4 := by
  rw [← Matrix.qreal_mul, Matrix.trace_qreal, inner_eq_qtr]
  ring

end QHerm

end OAI.NumberTheory.BSD

theorem Matrix.qreal_fromBlocks {ν : Type*}
    (A : Matrix ι η ℍ) (B : Matrix ι ν ℍ) (C : Matrix κ η ℍ) (D : Matrix κ ν ℍ) :
    (Matrix.fromBlocks A B C D).qreal =
      (Matrix.fromBlocks A.qreal B.qreal C.qreal D.qreal).submatrix
        (Equiv.sumProdDistrib ..) (Equiv.sumProdDistrib ..) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  cases i <;> cases j <;> rfl
