module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Canon
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

/-! Finite column objects (powers). -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Ob

/-- Stack structure of finite column object. -/
def colsStack (X : C.Ob) (ι : Type*) [Finite ι] : C.Stack ι := stack fun _ => X

/-- Object of columns indexed by ι with values in X. -/
def cols (X : C.Ob) (ι : Type*) [Finite ι] : C.Ob := (X.colsStack ι).total

variable [Finite ι] [Finite κ]

@[simp] theorem colsStack_total (X : C.Ob) : (X.colsStack ι).total = X.cols ι := rfl
@[simp] theorem colsStack_part (X : C.Ob) : (X.colsStack ι).part = fun _ => X := rfl

/-- Action of an arrow on columns, typed explicitly. -/
def colsMap (X Y : C.Ob) (ι : Type*) [Finite ι] (f : C.Arr) : C.Arr :=
  (X.colsStack ι).diag (Y.colsStack ι) fun _ => f

/-- Action of an arrow on columns. -/
def _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Arr.cols (f : C.Arr) (ι : Type*) [Finite ι] : C.Arr :=
  f.src.colsMap f.tgt ι f

section Scalar

variable {K : Type*} [Field K] [C.Linear K]

/-- Matrix action on columns. -/
def mtrx (X : C.Ob) (M : Matrix ι κ K) : C.Arr :=
  (X.colsStack κ).mat (X.colsStack ι) fun i j => X.sca (M i j)

/-- Row acting on columns. -/
def row (X : C.Ob) (f : ι → K) : C.Arr :=
  (X.colsStack ι).desc X fun i => X.sca (f i)

/-- Column acting from X to columns. -/
def col (X : C.Ob) (f : ι → K) : C.Arr :=
  (X.colsStack ι).lift X fun i => X.sca (f i)

end Scalar


variable [C.Tensor]

/-- Identify tensor product of two column objects with columns of a tensor product. -/
def tensorJoin (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ] : C.Arr :=
  ((X * Y).colsStack (ι × κ)).lift (X.cols ι * Y.cols κ)
    fun i => (X.colsStack ι).pr i.1 * (Y.colsStack κ).pr i.2

/-- Identify tensor product of a column object and a single object with columns of
a tensor product. -/
def tensorJoinRight (X Y : C.Ob) (ι : Type*) [Finite ι] : C.Arr :=
  ((X * Y).colsStack ι).lift (X.cols ι * Y)
    fun i => (X.colsStack ι).pr i * Y.id

def tensorJoinLeft (X Y : C.Ob) (κ : Type*) [Finite κ] : C.Arr :=
  ((X * Y).colsStack κ).lift (X * Y.cols κ)
    fun i => X.id * (Y.colsStack κ).pr i

/-- Tensor two cuts on columns, realizing the product on `(X * Y).cols (ι × κ)`. -/
def rowsTensor [C.Rectangle] (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]
    (U V : C.Cut) : C.Cut :=
  (X.tensorJoin Y ι κ).map (U * V)

end Ob

end OAI.NumberTheory.BSD.RADCOM.Sheet
