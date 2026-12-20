module
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

/-!
# Bilinear forms on quaternionic Hermitian matrices; block sums
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Quaternion Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD

abbrev Biform (ν : Type*) := QHerm ν →ₗ[ℝ] QHerm ν →ₗ[ℝ] ℝ

variable {ν ι κ : Type*}

namespace QHerm

variable (coord : ν ≃ ι × κ)

section
variable [DecidableEq ι] (A : ι → QHerm κ)

/-- Block diagonal form along given coordinates. -/
def blocks : QHerm ν where
  m := Matrix.of fun r s => if (coord r).1 = (coord s).1
    then A (coord r).1 (coord r).2 (coord s).2 else 0
  herm := by
    ext r s : 1
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : (coord r).1 = (coord s).1
    · rw [ite_eq_left h, ite_eq_left h.symm, star_apply, h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

lemma blocks_apply (r s : ν) :
    blocks coord A r s = if (coord r).1 = (coord s).1
      then A (coord r).1 (coord r).2 (coord s).2 else 0 := rfl

@[simp] lemma blocks_symm_apply (i j : ι) (r s : κ) :
    blocks coord A (coord.symm (i,r)) (coord.symm (j,s)) =
      if i = j then A i r s else 0 := by simp [blocks_apply]

@[simp] lemma submatrix_blocks (i : ι) :
    (blocks coord A).submatrix (fun r => coord.symm (i,r)) = A i := by
  ext r s : 2
  simp

def blocksLinear : (ι → QHerm κ) →ₗ[ℝ] QHerm ν where
  toFun := blocks coord
  map_add' A B := by
    ext r s : 2
    simp only [add_m, Matrix.add_apply, blocks_apply, Pi.add_apply]
    split <;> simp
  map_smul' c A := by
    ext r s : 2
    simp [blocks_apply, apply_ite (c • ·)]

@[simp] lemma blocksLinear_apply : blocksLinear coord A = blocks coord A := rfl

variable [Fintype ν] [Fintype ι] [Fintype κ]

lemma inner_blocks (X : QHerm ν) :
    ⟪blocks coord A, X⟫ =
      ∑ i, ⟪A i, X.submatrix (fun r => coord.symm (i,r))⟫ := by
  simp only [inner_eq_qtr, Matrix.qtr_sum_diag, Matrix.mul_apply, submatrix_m,
    Matrix.submatrix_apply]
  rw [← coord.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← coord.symm.sum_comp, Fintype.sum_prod_type]
  simp only [blocks_symm_apply, ite_mul, zero_mul]
  simp


lemma eval_blocks (x : QCol ν) :
    (blocks coord A).eval x =
      ∑ i, (A i).eval (x.submatrix (fun r => coord.symm (i,r)) id) := by
  simp only [← inner_rankOne, inner_blocks]
  rfl

end

end QHerm

namespace Biform

/-- Pull back along principal restriction. -/
def liftSub (f : ι → ν) (e : Biform ι) : Biform ν :=
  let s : QHerm ν →ₗ[ℝ] QHerm ι :=
    { toFun := fun A => A.submatrix f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.compl₁₂ s s

lemma liftSub_apply (f : ι → ν) (e : Biform ι) (X Y : QHerm ν) :
    liftSub f e X Y = e (X.submatrix f) (Y.submatrix f) := rfl

variable [Fintype ι] (coord : ν ≃ ι × κ) (e : ι → Biform κ)

/-- Sum on blocks along given coordinates. -/
def blocks : Biform ν :=
  ∑ i, liftSub (fun r => coord.symm (i,r)) (e i)

lemma blocks_apply (X Y : QHerm ν) :
    blocks coord e X Y =
      ∑ i, e i (X.submatrix (fun r => coord.symm (i,r)))
               (Y.submatrix (fun r => coord.symm (i,r))) := by
  simp [blocks, liftSub_apply]

end Biform

namespace C10

open QHerm

variable [Fintype ν] (a : ℝ) (q : QHerm ν)

lemma mixed_comm (X Y : QHerm ν) :
    ⟪X, Y.cong q.m⟫ = ⟪Y, X.cong q.m⟫ := by
  rw [real_inner_comm, ← inner_m, ← inner_m, cong_m, cong_m,
    Matrix.qInner_mul_right, Matrix.qInner_mul_left]
  simp [Matrix.mul_assoc]

def contract : Biform ν := by
  refine LinearMap.mk₂ ℝ (fun X Y => ⟪q, X⟫ * ⟪q, Y⟫ - a⁻¹ * ⟪X, Y.cong q.m⟫) ?_ ?_ ?_ ?_
  · intros; simp only [inner_add_right, inner_add_left]; ring
  · intros; rw [real_inner_smul_right, real_inner_smul_left, smul_eq_mul]; ring
  · intro X Y Z; simp only [mixed_comm q X, inner_add_right, inner_add_left]; ring
  · intro c X Y
    rw [real_inner_smul_right, mixed_comm q X (c • Y), mixed_comm q X Y, real_inner_smul_left,
      smul_eq_mul]
    ring

lemma contract_apply (X Y : QHerm ν) :
    contract a q X Y = ⟪q, X⟫ * ⟪q, Y⟫ - a⁻¹ * ⟪X, Y.cong q.m⟫ := rfl

lemma contract_symm (X Y : QHerm ν) :
    contract a q X Y = contract a q Y X := by
  rw [contract_apply, contract_apply, mixed_comm, mul_comm]

lemma mixed_rankOne (x y : QCol ν) :
    ⟪rankOne x, (rankOne y).cong q.m⟫ = ‖xᴴ * q.m * y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.inner_eq_qtr,
    inner_eq_qtr, rankOne_m, cong_m, rankOne_m, Matrix.mul_assoc, Matrix.qtr_mul_comm x]
  simp [Matrix.mul_assoc]

lemma contract_rankOne (x y : QCol ν) :
    contract a q (rankOne x) (rankOne y) =
      q.eval x * q.eval y - a⁻¹ * ‖xᴴ * q.m * y‖ ^ 2 := by
  rw [contract_apply, inner_rankOne, inner_rankOne, mixed_rankOne]

end C10
end OAI.NumberTheory.BSD
