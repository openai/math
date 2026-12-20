module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-! # Masks are orthogonal projections -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open scoped RealInnerProductSpace
variable {ι κ : Type}

namespace QMat

variable (s : Set ι) (t : Set κ) (A B : QMat ι κ)

theorem inner_rowsOn : ⟪A.rowsOn s, B⟫ = ⟪A, B.rowsOn s⟫ := by
  rw [inner_eq_tr, inner_eq_tr, adj_rowsOn, mul_rowsOn]

theorem inner_colsOn : ⟪A.colsOn t, B⟫ = ⟪A, B.colsOn t⟫ := by
  rw [inner_def, inner_def, adj_colsOn, mul_rowsOn]

theorem norm_rowsOn_le : ‖A.rowsOn s‖ ≤ ‖A‖ := by
  rcases norm_nonneg (A.rowsOn s) |>.eq_or_lt with h|h
  · exact h.symm.trans_le (norm_nonneg _)
  · apply le_of_mul_le_mul_right _ h
    rw [← pow_two, ← real_inner_self_eq_norm_sq, inner_rowsOn, rowsOn_idem]
    exact (le_abs_self _).trans (abs_real_inner_le_norm ..)

theorem norm_colsOn_le : ‖A.colsOn t‖ ≤ ‖A‖ := by
  rw [← norm_adj, adj_colsOn, ← norm_adj A]
  exact norm_rowsOn_le ..

/-- rowsOn as a continuous linear map. -/
def rowsOnL : QMat ι κ →L[ℝ] QMat ι κ :=
  (rowsOnLinear s).mkContinuous 1 fun A => by simpa using norm_rowsOn_le s A

@[simp] theorem rowsOnL_apply : rowsOnL s A = A.rowsOn s := rfl

@[fun_prop] theorem continuous_rowsOn : Continuous (fun A : QMat ι κ => A.rowsOn s) :=
  (rowsOnL s).continuous

/-- colsOn as a continuous linear map. -/
def colsOnL : QMat ι κ →L[ℝ] QMat ι κ :=
  (colsOnLinear t).mkContinuous 1 fun A => by simpa using norm_colsOn_le t A

@[simp] theorem colsOnL_apply : colsOnL t A = A.colsOn t := rfl

@[fun_prop] theorem continuous_colsOn : Continuous (fun A : QMat ι κ => A.colsOn t) :=
  (colsOnL t).continuous

end QMat

namespace HMat

variable (s : Set ι) (A B : HMat ι)

theorem inner_onSet : ⟪A.onSet s, B⟫ = ⟪A, B.onSet s⟫ := by
  change ⟪(A.onSet s).mat, B.mat⟫ = ⟪A.mat, (B.onSet s).mat⟫
  rw [mat_onSet, QMat.inner_colsOn, QMat.inner_rowsOn, mat_onSet, QMat.colsOn_rowsOn]

theorem norm_onSet_le : ‖A.onSet s‖ ≤ ‖A‖ :=
  (A.mat.rowsOn s |>.norm_colsOn_le s).trans (A.mat.norm_rowsOn_le s)

/-- onSet as a continuous linear map. -/
def onSetL : HMat ι →L[ℝ] HMat ι :=
  (onSetLinear s).mkContinuous 1 fun A => by simpa using norm_onSet_le s A

@[simp] theorem onSetL_apply : onSetL s A = A.onSet s := rfl

@[fun_prop] theorem continuous_onSet : Continuous (fun A : HMat ι => A.onSet s) :=
  (onSetL s).continuous

end HMat

end OAI.NumberTheory.BSD.RADCOM
