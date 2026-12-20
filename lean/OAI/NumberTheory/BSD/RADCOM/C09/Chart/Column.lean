module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols

/-!
# Column frames

Here an `X.Col` is a finite **column frame** on X: a finite set I indexing
the columns, together with a chosen biproduct stack displaying the
amplification by I. Having columns of arbitrary shape lets us use
carrier-preserving plus and product operations.

`Chart X.columnShell ℝ` is the type of scalar column charts: assignments
of degrees to cuts on these frames; `c.Law` and `c.Columns` are the two
main properties. Vector-valued versions use `Chart X.columnShell V` and
reduce via `c.map`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {G : Sheet}

namespace Sheet.Ob

structure Col (X : G.Ob) where
  I : Type
  [finite : Finite I]
  stack : G.Stack I
  part (i) : stack.part i = X

attribute [instance] Col.finite

namespace Col

variable {X : G.Ob}

abbrev total (A : X.Col) : G.Ob := A.stack.total
abbrev inc (A : X.Col) : A.I → G.Arr := A.stack.inc
abbrev pr (A : X.Col) : A.I → G.Arr := A.stack.pr

lemma inc_on (A : X.Col) (i : A.I) : A.inc i :ₒ X ⟶ A.total :=
  ⟨(A.stack.inc_on i).src.trans (A.part i), (A.stack.inc_on i).tgt⟩

lemma pr_on (A : X.Col) (i : A.I) : A.pr i :ₒ A.total ⟶ X :=
  ⟨(A.stack.pr_on i).src, (A.stack.pr_on i).tgt.trans (A.part i)⟩

def plus (A B : X.Col) : X.Col where
  I := A.I ⊕ B.I
  stack := A.stack.plus B.stack
  part
    | .inl i => A.part i
    | .inr i => B.part i

@[simp] lemma plus_total (A B : X.Col) :
    (A.plus B).total = A.total ⊞ B.total := rfl

end Col

variable (X : G.Ob)

def oneCol : X.Col where
  I := Unit
  stack := .single X
  part _ := rfl

def colsCol (ι : Type) [Finite ι] : X.Col where
  I := ι
  stack := X.colsStack ι
  part _ := rfl

abbrev columnShell : Shell G where
  F := X.Col
  Ok _ := True
  η := Col.total
  plus := Col.plus
  ok_plus _ _ := trivial
  eta_plus _ _ := rfl

@[simp] lemma oneCol_total : X.oneCol.total = X := rfl
@[simp] lemma oneCol_inc (i) : X.oneCol.inc i = X.id := rfl
@[simp] lemma oneCol_pr (i) : X.oneCol.pr i = X.id := rfl

@[simp] lemma colsCol_total (ι : Type) [Finite ι] :
    (X.colsCol ι).total = X.cols ι := rfl

variable {X}

@[simp] lemma Col.ok (A : X.Col) : X.columnShell.Ok A := trivial
@[simp] lemma columnShell_eta (A : X.Col) : X.columnShell.η A = A.total := rfl
@[simp] lemma columnShell_plus (A B : X.Col) : X.columnShell.plus A B = A.plus B := rfl

end Sheet.Ob

namespace Chart

variable {X : G.Ob}

/-- Degree on a single column (i.e., on X). -/
abbrev row {V : Type*} (c : Chart X.columnShell V) : Deg G.Cut V :=
  c.D X.oneCol

structure Columns (c : Chart X.columnShell ℝ) : Prop where
  inc (A : X.Col) (i) : c.Integral X.oneCol A (A.inc i)
  pr (A : X.Col) (i) : c.Integral A X.oneCol (A.pr i)

end Chart
end OAI.NumberTheory.BSD.RADCOM
