module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.End
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Sel
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Linear
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsTensor

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr

variable {C : Sheet} [C.Tensor] {ι κ ι' κ' : Type*}
  [Finite ι] [Finite κ] [Finite ι'] [Finite κ']

namespace Stack
variable (s : C.Stack ι) (t : C.Stack ι') (u : C.Stack κ) (v : C.Stack κ')
variable {X Y : C.Ob}
variable (hs : ∀ i, s.part i = X) (ht : ∀ i, t.part i = X)
    (hu : ∀ i, u.part i = Y) (hv : ∀ i, v.part i = Y)
variable (M : Matrix ι' ι X.End) (N : Matrix κ' κ Y.End)

omit [C.Tensor] in
include hs ht in
theorem compare_opMat (s' : C.Stack ι) (t' : C.Stack ι')
    (hs' : ∀ i, s'.part i = X) (ht' : ∀ i, t'.part i = X) :
    t.compare t' ⊚ s.opMat t M = s'.opMat t' M ⊚ s.compare s' := by
  apply Stack.compare_square
  · funext i; rw [hs, hs']
  · funext i; rw [ht, ht']
  · exact s.opMat_on t M
  · exact s'.opMat_on t' M
  · intro i j; rw [s.pr_opMat_inc t hs ht, s'.pr_opMat_inc t' hs' ht']

include hs ht hu hv in
theorem tensor_opMat :
    (s.tensor u).opMat (t.tensor v) (Matrix.kroneckerMap Ob.Hom.tensor M N) =
      s.opMat t M * u.opMat v N := by
  symm
  rw [eq_opMat_iff _ _ (by simp [hs,hu]) (by simp [ht,hv]) _ (by simp)]
  intro i j
  rw [tensor_pr, tensor_inc, ← comp_mul_comp, ← comp_mul_comp]
  · rw [s.pr_opMat_inc t hs ht, u.pr_opMat_inc v hu hv]
    rfl
  all_goals simp

include hs ht in
theorem tensorRight_opMat (Y : C.Ob) :
    (s.tensorRight Y).opMat (t.tensorRight Y) (M.map (X.endRight Y)) =
      s.opMat t M * Y.id := by
  symm
  rw [eq_opMat_iff _ _ (by simp [hs]) (by simp [ht]) _ (by simp)]
  intro i j
  rw [tensorRight_pr, tensorRight_inc, ← comp_mul_id, ← comp_mul_id]
  · rw [s.pr_opMat_inc t hs ht]
    rfl
  all_goals simp

include hs ht in
theorem tensorLeft_opMat (Y : C.Ob) :
    (s.tensorLeft Y).opMat (t.tensorLeft Y) (M.map (X.endLeft Y)) =
      Y.id * s.opMat t M := by
  symm
  rw [eq_opMat_iff _ _ (by simp [hs]) (by simp [ht]) _ (by simp)]
  intro i j
  rw [tensorLeft_pr, tensorLeft_inc, ← id_mul_comp, ← id_mul_comp]
  · rw [s.pr_opMat_inc t hs ht]
    rfl
  all_goals simp

end Stack

namespace Ob
variable (X Y : C.Ob)
variable (M : Matrix ι' ι X.End) (N : Matrix κ' κ Y.End)

theorem tensorJoin_opMat :
    X.tensorJoin Y ι' κ' ⊚ (X.opMat M * Y.opMat N) =
      (X * Y).opMat (Matrix.kroneckerMap Hom.tensor M N) ⊚ X.tensorJoin Y ι κ := by
  unfold opMat
  rw [tensorJoin_eq, tensorJoin_eq, ← Stack.tensor_opMat]
  · apply Stack.compare_opMat <;> exact fun _ => rfl
  all_goals exact fun _ => rfl

theorem tensorJoinRight_opMat :
    X.tensorJoinRight Y ι' ⊚ (X.opMat M * Y.id) =
      (X * Y).opMat (M.map (X.endRight Y)) ⊚ X.tensorJoinRight Y ι := by
  unfold opMat
  rw [tensorJoinRight_eq, tensorJoinRight_eq, ← Stack.tensorRight_opMat]
  · apply Stack.compare_opMat <;> exact fun _ => rfl
  all_goals exact fun _ => rfl

theorem tensorJoinLeft_opMat :
    X.tensorJoinLeft Y κ' ⊚ (X.id * Y.opMat N) =
      (X * Y).opMat (N.map (Y.endLeft X)) ⊚ X.tensorJoinLeft Y κ := by
  unfold opMat
  rw [tensorJoinLeft_eq, tensorJoinLeft_eq, ← Stack.tensorLeft_opMat]
  · apply Stack.compare_opMat <;> exact fun _ => rfl
  all_goals exact fun _ => rfl

omit [C.Tensor] in
theorem cols_opMat {f : C.Arr} (hf : f :ₒ X ⟶ Y) (P : Matrix ι' ι Y.End)
    (h : ∀ i j, f ⊚ (M i j).arr = (P i j).arr ⊚ f) :
    f.cols ι' ⊚ X.opMat M = Y.opMat P ⊚ f.cols ι := by
  rw [Arr.cols_eq _ hf, Arr.cols_eq _ hf]
  exact X.opMat_natural M P ⟨f,hf⟩ h

omit [C.Tensor] in
theorem sel_cols {f : C.Arr} (hf : f :ₒ X ⟶ Y) (g : ι' → ι) :
    Y.sel g ⊚ f.cols ι = f.cols ι' ⊚ X.sel g := by
  rw [Arr.cols_eq _ hf, Arr.cols_eq _ hf, sel_colsMap]

/-- Product formula with a coefficient intertwiner `f`, allowing
selection of output rows via `g`. -/
theorem tensorJoin_opMat_rows {Z : C.Ob} {f : C.Arr} (hf : f :ₒ X * Y ⟶ Z)
    {ρ : Type*} [Finite ρ] (g : ρ → ι' × κ')
    (P : Matrix ρ (ι × κ) Z.End)
    (h : ∀ i j k, f ⊚ ((M (g i).1 j).arr * (N (g i).2 k).arr) =
      (P i (j,k)).arr ⊚ f) :
    Z.sel g ⊚ f.cols (ι' × κ') ⊚ X.tensorJoin Y ι' κ' ⊚ (X.opMat M * Y.opMat N) =
      Z.opMat P ⊚ f.cols (ι × κ) ⊚ X.tensorJoin Y ι κ := by
  rw [tensorJoin_opMat, ← comp_assoc, sel_cols (X * Y) Z hf, comp_assoc,
    ← comp_assoc ((X * Y).sel g), sel_opMat,
    ← comp_assoc, cols_opMat _ _ _ hf P, comp_assoc]
  rintro i ⟨j,k⟩
  exact h i j k

variable (f : ι' → ι) (g : κ' → κ)

theorem tensorJoin_sel :
    X.tensorJoin Y ι' κ' ⊚ (X.sel f * Y.sel g) =
      (X * Y).sel (Prod.map f g) ⊚ X.tensorJoin Y ι κ := by
  apply ((X * Y).colsStack (ι' × κ')).pr_ext (X := X.cols ι * Y.cols κ) (by simp) (by simp)
  rintro ⟨i,j⟩
  rw [← comp_assoc, pr_tensorJoin, ← comp_mul_comp]
  · rw [pr_sel, pr_sel, pr_sel_assoc, Prod.map_apply, pr_tensorJoin]
  all_goals simp

theorem tensorJoinRight_sel :
    X.tensorJoinRight Y ι' ⊚ (X.sel f * Y.id) =
      (X * Y).sel f ⊚ X.tensorJoinRight Y ι := by
  apply ((X * Y).colsStack ι').pr_ext (X := X.cols ι * Y) (by simp) (by simp)
  intro i
  rw [← comp_assoc, pr_tensorJoinRight, ← comp_mul_id]
  · rw [pr_sel, pr_sel_assoc, pr_tensorJoinRight]
  · simp

theorem tensorJoinLeft_sel :
    X.tensorJoinLeft Y κ' ⊚ (X.id * Y.sel g) =
      (X * Y).sel g ⊚ X.tensorJoinLeft Y κ := by
  apply ((X * Y).colsStack κ').pr_ext (X := X * Y.cols κ) (by simp) (by simp)
  intro i
  rw [← comp_assoc, pr_tensorJoinLeft, ← id_mul_comp]
  · rw [pr_sel, pr_sel_assoc, pr_tensorJoinLeft]
  · simp

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
