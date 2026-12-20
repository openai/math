module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Grid

/-!
# Column amplification of a stack

A short name for a case of `Stack.transp`. On columns indexed by
`p.I`, decompose the common base object as a stack. Collect columns
by part-index; thus again a stack on the same index type, with
columns in each part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Col
variable {C : Sheet} {X : C.Ob} {ι : Type*} [Finite ι]
variable (p : X.Col) (s : C.Stack ι) (h : s.total = X)

def collect : C.Stack ι :=
  p.stack.transp (fun _ => s) (fun i => (s.part i).colsStack p.I)
    (fun j => (p.part j).trans h.symm) (fun _ _ => rfl)

@[simp, wt] theorem collect_total : (p.collect s h).total = p.total := rfl

@[simp, wt] theorem collect_part (i) :
    (p.collect s h).part i = (s.part i).cols p.I := rfl

theorem collect_inc_inc (i : ι) (j : p.I) :
    (p.collect s h).inc i ⊚ ((s.part i).colsStack p.I).inc j = p.inc j ⊚ s.inc i :=
  p.stack.transp_inc_inc (fun _ => s) (fun i => (s.part i).colsStack p.I)
    (fun j => (p.part j).trans h.symm) (fun _ _ => rfl) j i

theorem collect_pr_pr (i : ι) (j : p.I) :
    ((s.part i).colsStack p.I).pr j ⊚ (p.collect s h).pr i = s.pr i ⊚ p.pr j :=
  p.stack.transp_pr_pr (fun _ => s) (fun i => (s.part i).colsStack p.I)
    (fun j => (p.part j).trans h.symm) (fun _ _ => rfl) j i

theorem pr_inc_collect (i : ι) (j : p.I) :
    p.pr j ⊚ (p.collect s h).inc i =
      s.inc i ⊚ ((s.part i).colsStack p.I).pr j :=
  p.stack.pr_inc_transp (fun _ => s) (fun i => (s.part i).colsStack p.I)
    (fun j => (p.part j).trans h.symm) (fun _ _ => rfl) j i

theorem collect_pr_inc (i : ι) (j : p.I) :
    (p.collect s h).pr i ⊚ p.inc j =
      ((s.part i).colsStack p.I).inc j ⊚ s.pr i :=
  p.stack.transp_pr_inc (fun _ => s) (fun i => (s.part i).colsStack p.I)
    (fun j => (p.part j).trans h.symm) (fun _ _ => rfl) j i

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Col
