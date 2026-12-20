module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt

/-! Typing for column operations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}
open scoped Classical

namespace Arr
variable (f : C.Arr) (ι : Type*) [Finite ι]

theorem cols_on : f.cols ι :ₒ f.src.cols ι ⟶ f.tgt.cols ι := ⟨rfl,rfl⟩

@[simp, wt] theorem src_cols : (f.cols ι).src = f.src.cols ι := rfl
@[simp, wt] theorem tgt_cols : (f.cols ι).tgt = f.tgt.cols ι := rfl

end Arr

namespace Ob

attribute [wt] colsStack_total colsStack_part

variable (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]

@[wt] theorem colsStack_part_apply (i : ι) : (X.colsStack ι).part i = X := rfl

section
variable (f : C.Arr)

theorem colsMap_on : X.colsMap Y ι f :ₒ X.cols ι ⟶ Y.cols ι := ⟨rfl,rfl⟩

@[simp, wt] theorem src_colsMap : (X.colsMap Y ι f).src = X.cols ι := rfl
@[simp, wt] theorem tgt_colsMap : (X.colsMap Y ι f).tgt = Y.cols ι := rfl

end

section
variable {ι κ} {K : Type*} [Field K] [C.Linear K] (M : Matrix ι κ K) (f : ι → K)

theorem mtrx_on : X.mtrx M :ₒ X.cols κ ⟶ X.cols ι := ⟨rfl,rfl⟩

@[simp, wt] theorem src_mtrx : (X.mtrx M).src = X.cols κ := rfl
@[simp, wt] theorem tgt_mtrx : (X.mtrx M).tgt = X.cols ι := rfl

theorem col_on : X.col f :ₒ X ⟶ X.cols ι := ⟨rfl,rfl⟩

@[simp, wt] theorem src_col : (X.col f).src = X := rfl
@[simp, wt] theorem tgt_col : (X.col f).tgt = X.cols ι := rfl

theorem row_on : X.row f :ₒ X.cols ι ⟶ X := ⟨rfl,rfl⟩

@[simp, wt] theorem src_row : (X.row f).src = X.cols ι := rfl
@[simp, wt] theorem tgt_row : (X.row f).tgt = X := rfl

end

variable [C.Tensor]

theorem tensorJoin_on : X.tensorJoin Y ι κ :ₒ X.cols ι * Y.cols κ ⟶ (X * Y).cols (ι × κ) := ⟨rfl,rfl⟩

@[simp, wt] theorem src_tensorJoin : (X.tensorJoin Y ι κ).src = X.cols ι * Y.cols κ := rfl
@[simp, wt] theorem tgt_tensorJoin : (X.tensorJoin Y ι κ).tgt = (X * Y).cols (ι × κ) := rfl

theorem tensorJoinRight_on : X.tensorJoinRight Y ι :ₒ X.cols ι * Y ⟶ (X * Y).cols ι := ⟨rfl,rfl⟩

@[simp, wt] theorem src_tensorJoinRight : (X.tensorJoinRight Y ι).src = X.cols ι * Y := rfl
@[simp, wt] theorem tgt_tensorJoinRight : (X.tensorJoinRight Y ι).tgt = (X * Y).cols ι := rfl

theorem tensorJoinLeft_on : X.tensorJoinLeft Y κ :ₒ X * Y.cols κ ⟶ (X * Y).cols κ := ⟨rfl,rfl⟩

@[simp, wt] theorem src_tensorJoinLeft : (X.tensorJoinLeft Y κ).src = X * Y.cols κ := rfl
@[simp, wt] theorem tgt_tensorJoinLeft : (X.tensorJoinLeft Y κ).tgt = (X * Y).cols κ := rfl

@[wt] theorem rowsTensor_le_full [C.Rectangle] (U V : C.Cut) :
    X.rowsTensor Y ι κ U V ≤ ((X * Y).cols (ι × κ)).full :=
  (X.tensorJoin Y ι κ).map_le_full _

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
