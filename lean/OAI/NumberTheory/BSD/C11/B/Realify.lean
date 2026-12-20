module
public import OAI.NumberTheory.BSD.C09.Quaternion.Realify
public import OAI.NumberTheory.BSD.C04.Herm.Defs

/-!
# Realification and its adjoint

`QHerm.realify` takes quaternionic Hermitian forms to real forms. Its adjoint
`QHerm.quatify` sends rank-one real tests back to rank-one quaternionic
tests. Both linear maps preserve PSD and PD.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.QHerm

variable {ι : Type*}

/-- Real quadratic form associated to a quaternionic Hermitian form,
using the standard four real coordinates within each quaternion. -/
def realify : QHerm ι →ₗ[ℝ] Herm (ι × Fin 4) ℝ where
  toFun A := ⟨A.m.qreal, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.qreal_conjTranspose,
      herm]⟩
  map_add' A B := Herm.mat_injective (Matrix.qreal_add A.m B.m)
  map_smul' c A := Herm.mat_injective (Matrix.qreal_smul c A.m)

@[simp] lemma realify_mat (A : QHerm ι) : (realify A).mat = A.m.qreal := rfl

@[simp] lemma realify_one [DecidableEq ι] :
    realify (1 : QHerm ι) = 1 :=
  Herm.mat_injective (by rw [realify_mat, one_m, Matrix.qreal_one, Herm.mat_one])

variable [Fintype ι]

lemma realify_quad (A : QHerm ι) (u : ι × Fin 4 → ℝ) :
    (realify A).quad u = A.eval (QCol.realEquiv.symm u) := by
  rw [Herm.quad_eq, star_trivial, eval_eq_inner, ← QCol.dotProduct_realEquiv, QCol.realEquiv_mul,
    QCol.realEquiv.apply_symm_apply, realify_mat]

lemma realify_nonneg_iff {A : QHerm ι} : 0 ≤ realify A ↔ 0 ≤ A := by
  rw [Herm.nonneg_iff_quad, nonneg_iff]
  simp only [realify_quad, QCol.realEquiv.symm.surjective.forall]

lemma realify_le_iff {A B : QHerm ι} : realify A ≤ realify B ↔ A ≤ B := by
  rw [← sub_nonneg, ← map_sub, realify_nonneg_iff, sub_nonneg]

lemma realify_injective : Function.Injective (realify (ι := ι)) :=
  fun _ _ h => (realify_le_iff.mp h.le).antisymm (realify_le_iff.mp h.ge)

lemma realify_pd_iff {A : QHerm ι} : (realify A).PD ↔ A.PD := by
  rw [Herm.pd_iff_quad, QCol.realEquiv.surjective.forall]
  simp [PD, realify_quad]

/-- Push real tests to quaternionic tests, adjoint to `realify`. -/
def quatify : Herm (ι × Fin 4) ℝ →ₗ[ℝ] QHerm ι where
  toFun X :=
    let b := stdOrthonormalBasis ℝ (QHerm ι)
    ∑ i, ⟪X.mat, (b i).m.qreal⟫ • b i
  map_add' _ _ := by simp only [Herm.mat_add, inner_add_left, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Herm.mat_smul, real_inner_smul_left, mul_smul, RingHom.id_apply, Finset.smul_sum]

lemma quatify_inner (X : Herm (ι × Fin 4) ℝ) (A : QHerm ι) :
    ⟪quatify X, A⟫ = ⟪X.mat, (realify A).mat⟫ := by
  let b := stdOrthonormalBasis ℝ (QHerm ι)
  change ⟪∑ i, ⟪X.mat, (b i).m.qreal⟫ • b i, A⟫ =
    ⟪X.mat, Matrix.qrealLinear (mLinear A)⟫
  conv_rhs => rw [← b.sum_repr' A]
  simp only [sum_inner, real_inner_smul_left, map_sum, map_smul, inner_sum,
    real_inner_smul_right, mLinear_apply, Matrix.qrealLinear_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma quatify_inner_trace (X : Herm (ι × Fin 4) ℝ) (A : QHerm ι) :
    ⟪quatify X, A⟫ = (X.mat * (realify A).mat).trace := by
  rw [quatify_inner]
  conv_rhs => rw [← (realify A).transpose_mat]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.frobenius_inner, mul_comm]

lemma quatify_realify (A : QHerm ι) :
    quatify (realify A) = (4 : ℝ) • A := by
  refine ext_inner_right ℝ fun B => ?_
  rw [quatify_inner, realify_mat, realify_mat, Matrix.inner_qreal,
    real_inner_smul_left, inner_m]

lemma quatify_outer (u : ι × Fin 4 → ℝ) :
    quatify (Herm.outer u) = rankOne (QCol.realEquiv.symm u) := by
  refine ext_inner_right ℝ fun A => ?_
  rw [quatify_inner_trace, rankOne_inner, ← realify_quad, Matrix.trace_mul_comm]
  simp only [Herm.quad_eq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Herm.outer_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma quatify_eval (X : Herm (ι × Fin 4) ℝ) (x : QCol ι) :
    (quatify X).eval x = ∑ k : Unit × Fin 4, X.quad (fun i => x.qreal i k) := by
  rw [← inner_rankOne, quatify_inner_trace, realify_mat, rankOne_m,
    Matrix.qreal_mul, Matrix.qreal_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Herm.quad_eq, star_trivial, Matrix.mulVec, dotProduct]

lemma quatify_nonneg {X : Herm (ι × Fin 4) ℝ} (h : 0 ≤ X) :
    0 ≤ quatify X := by
  rw [nonneg_iff]
  intro x
  rw [quatify_eval]
  exact Finset.sum_nonneg fun _ _ => Herm.quad_nonneg h _

lemma quatify_mono : Monotone (quatify (ι := ι)) := by
  intro X Y h
  rw [← sub_nonneg, ← map_sub]
  exact quatify_nonneg (sub_nonneg.mpr h)

lemma quatify_pd {X : Herm (ι × Fin 4) ℝ} (h : X.PD) :
    (quatify X).PD := by
  intro x hx
  rw [quatify_eval]
  apply Finset.sum_pos' (fun _ _ => Herm.quad_nonneg h.nonneg _)
  refine ⟨((),0), Finset.mem_univ _, h.quad_pos ?_⟩
  rw [show (fun i => x.qreal i ((),0)) = QCol.realEquiv x by
    funext; rw [Matrix.qreal_apply, qb_zero, mul_one, QCol.realEquiv_apply]]
  simpa using hx

variable {κ : Type*}

open scoped Quaternion

lemma realify_cong (A : QHerm ι) (M : Matrix κ ι ℍ) :
    realify (A.cong M) = (realify A).push M.qreal := by
  apply Herm.mat_injective
  rw [realify_mat, cong_m, Matrix.qreal_mul, Matrix.qreal_mul, Matrix.qreal_conjTranspose,
    Herm.mat_push, realify_mat, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma quatify_push_qreal [Fintype κ] (X : Herm (ι × Fin 4) ℝ) (M : Matrix κ ι ℍ) :
    quatify (X.push M.qreal) = (quatify X).cong M := by
  refine ext_inner_right ℝ fun A => ?_
  have h : ⟪(quatify X).cong M, A⟫ = ⟪quatify X, A.cong Mᴴ⟫ := by
    rw [← inner_m, ← inner_m, cong_m, cong_m, Matrix.qInner_mul_right, Matrix.qInner_mul_left,
      Matrix.mul_assoc]
  rw [h, quatify_inner_trace, quatify_inner_trace, realify_cong, Matrix.qreal_conjTranspose,
    Herm.mat_push, Herm.mat_push, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm M.qreal]
  simp only [Matrix.mul_assoc]

end OAI.NumberTheory.BSD.QHerm
