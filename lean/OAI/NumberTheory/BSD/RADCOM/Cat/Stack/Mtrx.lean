module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Scalar
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
public import Mathlib.Data.Matrix.Basic

/-! Scalar matrices on columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Ob
open Arr
variable {K : Type*} [Field K] [C.Linear K] {τ : Type*} (X Y : C.Ob)

section
variable [Finite ι] [Finite κ]

theorem pr_mtrx_inc (M : Matrix ι κ K) (i j) :
    (X.colsStack ι).pr i ⊚ X.mtrx M ⊚ (X.colsStack κ).inc j = X.sca (M i j) :=
  Stack.pr_mat_inc _ _ (M := fun i j => X.sca (M i j)) (fun _ _ => X.sca_on _) i j

theorem eq_mtrx_iff {f : C.Arr} (M : Matrix ι κ K) (hf : f :ₒ X.cols κ ⟶ X.cols ι) :
    f = X.mtrx M ↔
      ∀ i j, (X.colsStack ι).pr i ⊚ f ⊚ (X.colsStack κ).inc j = X.sca (M i j) :=
  Stack.eq_mat_iff _ _ (fun _ _ => X.sca_on _) hf

theorem pr_mtrx (M : Matrix ι κ K) (i) :
    (X.colsStack ι).pr i ⊚ X.mtrx M = X.row (M i) :=
  Stack.pr_mat _ _ _ i

theorem mtrx_inc (M : Matrix ι κ K) (j) :
    X.mtrx M ⊚ (X.colsStack κ).inc j = X.col (fun i => M i j) :=
  Stack.mat_inc _ _ _ j

theorem pr_col (a : ι → K) (i) :
    (X.colsStack ι).pr i ⊚ X.col a = X.sca (a i) :=
  Stack.pr_lift _ (f := fun i => X.sca (a i)) (fun _ => X.sca_on _) i

theorem row_inc (a : ι → K) (i) :
    X.row a ⊚ (X.colsStack ι).inc i = X.sca (a i) :=
  Stack.desc_inc _ (f := fun i => X.sca (a i)) (fun _ => X.sca_on _) i

theorem mtrx_zero : X.mtrx (0 : Matrix ι κ K) = (X.cols κ).zero (X.cols ι) := by
  simp only [mtrx, Matrix.zero_apply, sca_zero]
  exact Stack.mat_zero ..

theorem mtrx_neg (a : Matrix ι κ K) : X.mtrx (-a) = -X.mtrx a := by
  simp only [mtrx, Matrix.neg_apply, sca_neg, Stack.mat_neg]

theorem mtrx_add (a b : Matrix ι κ K) : X.mtrx (a+b) = X.mtrx a + X.mtrx b := by
  simp only [mtrx, Matrix.add_apply, sca_add]
  rw [Stack.mat_add]
  simp

theorem mtrx_sub (a b : Matrix ι κ K) : X.mtrx (a-b) = X.mtrx a - X.mtrx b := by
  simp only [mtrx, Matrix.sub_apply, sca_sub]
  rw [Stack.mat_sub]
  simp

theorem mtrx_smul (x : K) (a : Matrix ι κ K) : X.mtrx (x • a) = x • X.mtrx a := by
  simp only [mtrx, Matrix.smul_apply, smul_eq_mul, ← smul_sca, Stack.mat_smul]

theorem row_zero : X.row (0 : ι → K) = (X.cols ι).zero X := by
  simp only [row, Pi.zero_apply, sca_zero]
  exact Stack.desc_zero ..

theorem row_neg (a : ι → K) : X.row (-a) = -X.row a := by
  simp only [row, Pi.neg_apply, sca_neg, Stack.desc_neg]

theorem row_add (a b : ι → K) : X.row (a+b) = X.row a + X.row b := by
  simp only [row, Pi.add_apply, sca_add]
  rw [Stack.desc_add]
  simp

theorem row_sub (a b : ι → K) : X.row (a-b) = X.row a - X.row b := by
  simp only [row, Pi.sub_apply, sca_sub]
  rw [Stack.desc_sub]
  simp

theorem row_smul (x : K) (a : ι → K) : X.row (x • a) = x • X.row a := by
  simp only [row, Pi.smul_apply, smul_eq_mul, ← smul_sca, Stack.desc_smul]

theorem col_zero : X.col (0 : ι → K) = X.zero (X.cols ι) := by
  simp only [col, Pi.zero_apply, sca_zero]
  exact Stack.lift_zero ..

theorem col_neg (a : ι → K) : X.col (-a) = -X.col a := by
  simp only [col, Pi.neg_apply, sca_neg, Stack.lift_neg]

theorem col_add (a b : ι → K) : X.col (a+b) = X.col a + X.col b := by
  simp only [col, Pi.add_apply, sca_add]
  rw [Stack.lift_add]
  simp

theorem col_sub (a b : ι → K) : X.col (a-b) = X.col a - X.col b := by
  simp only [col, Pi.sub_apply, sca_sub]
  rw [Stack.lift_sub]
  simp

theorem col_smul (x : K) (a : ι → K) : X.col (x • a) = x • X.col a := by
  simp only [col, Pi.smul_apply, smul_eq_mul, ← smul_sca, Stack.lift_smul]

variable {f : C.Arr}

theorem mtrx_natural (M : Matrix ι κ K) (h : f :ₒ X ⟶ Y) :
    Y.mtrx M ⊚ f.cols κ = f.cols ι ⊚ X.mtrx M := by
  rw [Arr.cols_eq κ h, Arr.cols_eq ι h]
  unfold mtrx colsMap
  rw [Stack.mat_diag, Stack.diag_mat]
  · simp only [sca_comp _ h.tgt, comp_sca _ h.src]
  all_goals exact fun _ => h

theorem row_natural (a : ι → K) (h : f :ₒ X ⟶ Y) :
    Y.row a ⊚ f.cols ι = f ⊚ X.row a := by
  rw [Arr.cols_eq ι h]
  unfold row colsMap
  rw [Stack.desc_diag, Stack.comp_desc _ h]
  · simp only [sca_comp _ h.tgt, comp_sca _ h.src]
  · exact fun _ => h

theorem col_natural (a : ι → K) (h : f :ₒ X ⟶ Y) :
    Y.col a ⊚ f = f.cols ι ⊚ X.col a := by
  rw [Arr.cols_eq ι h]
  unfold col colsMap
  rw [Stack.diag_lift, Stack.lift_comp _ h]
  · simp only [sca_comp _ h.tgt, comp_sca _ h.src]
  · exact fun _ => h

theorem mtrx_diagonal [DecidableEq ι] (d : ι → K) :
    X.mtrx (Matrix.diagonal d) = (X.colsStack ι).diag (X.colsStack ι) (fun i => X.sca (d i)) := by
  rw [Stack.diag_eq_mat]
  · unfold mtrx
    simp only [Matrix.diagonal_apply, apply_ite (X.sca),sca_zero,colsStack_part]
  · exact fun _ => X.sca_on _

theorem mtrx_one [DecidableEq ι] : X.mtrx (1 : Matrix ι ι K) = (X.cols ι).id := by
  change X.mtrx (Matrix.diagonal (fun _ => 1)) = _
  rw [mtrx_diagonal, X.sca_one]
  exact (X.colsStack ι).diag_id

theorem col_single_one [DecidableEq ι] (i : ι) :
    X.col (Pi.single i (1 : K)) = (X.colsStack ι).inc i := by
  apply (X.colsStack ι).pr_ext (X.col_on _) ((X.colsStack ι).inc_on i)
  intro j
  rw [pr_col]
  by_cases e : j = i
  · subst j; rw [Stack.pr_inc]; simp
  · rw [Stack.pr_inc_ne _ e]; simp [e]

theorem row_single_one [DecidableEq ι] (i : ι) :
    X.row (Pi.single i (1 : K)) = (X.colsStack ι).pr i := by
  apply (X.colsStack ι).inc_ext (X.row_on _) ((X.colsStack ι).pr_on i)
  intro j
  rw [row_inc]
  by_cases e : j = i
  · subst j; rw [Stack.pr_inc]; simp
  · rw [Stack.pr_inc_ne _ (Ne.symm e)]; simp [e]

theorem mtrx_vecMulVec (a : ι → K) (b : κ → K) :
    X.mtrx (Matrix.vecMulVec a b) = X.col a ⊚ X.row b := by
  unfold mtrx col row
  rw [Stack.lift_desc]
  · simp only [Matrix.vecMulVec_apply, sca_mul]
  · exact fun _ => X.sca_on _

theorem map_mtrx_box_le (M : Matrix ι κ K) {U : C.Cut} (h : U ≤ X.full) :
    (X.mtrx M).map ((X.colsStack κ).box (fun _ => U)) ≤
      (X.colsStack ι).box (fun _ => U) := by
  rw [mtrx,Stack.map_mat_box_le_iff]
  · exact fun i j => (C.scalar K (M i j)).stable X U h
  · exact fun i j => X.sca_on _

end

open scoped Matrix

section
variable [Fintype κ] [Finite ι] [Finite τ]

theorem mtrx_mul (M : Matrix ι κ K) (N : Matrix κ τ K) :
    X.mtrx (M * N) = X.mtrx M ⊚ X.mtrx N := by
  unfold mtrx
  rw [Stack.mat_comp_mat]
  · simp only [Matrix.mul_apply, sca_sumAll, sca_mul, colsStack_part]
  · exact fun i j => X.sca_on _

theorem col_mulVec (M : Matrix ι κ K) (a : κ → K) :
    X.col (M *ᵥ a) = X.mtrx M ⊚ X.col a := by
  unfold mtrx col
  rw [Stack.mat_lift]
  · simp only [Matrix.mulVec, dotProduct, sca_sumAll, sca_mul, colsStack_part]
  · exact fun _ => X.sca_on _

theorem row_vecMul (a : κ → K) (M : Matrix κ ι K) :
    X.row (a ᵥ* M) = X.row a ⊚ X.mtrx M := by
  unfold mtrx row
  rw [Stack.desc_mat]
  · simp only [Matrix.vecMul, dotProduct, sca_sumAll, sca_mul, colsStack_part]
  · exact fun _ _ => X.sca_on _

theorem row_col (a b : κ → K) :
    X.row a ⊚ X.col b = X.sca (a ⬝ᵥ b) := by
  unfold row col
  rw [Stack.desc_lift]
  · simp only [dotProduct, sca_sumAll, sca_mul]
  · exact fun _ => X.sca_on _

theorem mono_mtrx [DecidableEq ι] (M : Matrix κ ι K) (N : Matrix ι κ K) (h : N * M = 1) :
    (X.mtrx M).Mono := by
  apply mono_of_left_inv (g := X.mtrx N)
  rw [← mtrx_mul, h, mtrx_one, src_mtrx]

theorem epi_mtrx [DecidableEq ι] (M : Matrix ι κ K) (N : Matrix κ ι K) (h : M * N = 1) :
    (X.mtrx M).Epi := by
  apply epi_of_right_inv (g := X.mtrx N)
  rw [← mtrx_mul, h, mtrx_one, tgt_mtrx]

@[wt] theorem iso_mtrx_unit [DecidableEq κ] (M : (Matrix κ κ K)ˣ) :
    (X.mtrx (M : Matrix κ κ K)).Iso :=
  ⟨X.mono_mtrx _ _ M.inv_val, X.epi_mtrx _ _ M.val_inv⟩

theorem iso_mtrx [DecidableEq κ] {M : Matrix κ κ K} (h : IsUnit M) : (X.mtrx M).Iso := by
  obtain ⟨M,rfl⟩ := h
  exact X.iso_mtrx_unit M

end
end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
