module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Degree
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Amp

/-!
# Grading a column chart (definitions)

`Chart.grade` uses canonical columns on the base to define degrees on arbitrary
column frames on the graded object, by grading along the amplified filtration.

`Chart.gradeAt` is a variant not requiring definitional equality of base and graded
object with chart carriers.

`Chart.GradeLink` expresses the grading rule more generally, along any compatible pair
of column frames and amplified filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet} {γ : Type} [Finite γ] {W V : C.Ob}

namespace Sheet.Fil

/-- Amplification from frame `a` to frame `b`, allowing equivalence on index types.
Typically `W = f.base` and `V = f.gr`. -/
def ColAmp (f g : C.Fil γ) (a : W.Col) (b : V.Col) : Prop :=
  ∃ e : b.I ≃ a.I, f.Amp g (a.stack.reindex e) b.stack

/-- Canonical amplification to `b`. -/
def toCol (f : C.Fil γ) (b : f.gr.Col) : C.Fil γ :=
  f.amp (f.base.colsStack b.I) b.stack b.part

@[simp, wt] theorem toCol_base (f : C.Fil γ) (b : f.gr.Col) :
    (f.toCol b).base = f.base.cols b.I := rfl

@[simp, wt] theorem toCol_stack_total (f : C.Fil γ) (b : f.gr.Col) :
    (f.toCol b).stack.total = b.total := rfl

@[simp] theorem toCol_gr (f : C.Fil γ) (b : f.gr.Col) :
    (f.toCol b).gr = b.total := rfl

@[simp, wt] theorem toCol_stack_part (f : C.Fil γ) (b : f.gr.Col) (i : γ) :
    (f.toCol b).stack.part i = (f.stack.part i).cols b.I := rfl

open Classical in
/-- Version of `toCol` without definitional hypothesis. -/
def toColAt (f : C.Fil γ) (b : V.Col) : C.Fil γ :=
  if h : V = f.gr then
    f.amp (f.base.colsStack b.I) b.stack (fun i => (b.part i).trans h)
  else f.cols b.I

@[simp] theorem toColAt_eq (f : C.Fil γ) (b : f.gr.Col) : f.toColAt b = f.toCol b :=
  dite_eq_left rfl

end Sheet.Fil

namespace Chart

variable [C.Length] {A : Type*} [AddCommGroup A] [Module ℝ A]

def grade (f : C.Fil γ) (d : Chart f.base.columnShell A) (s : γ → A) :
    Chart f.gr.columnShell A where
  D b := (d.D (f.base.colsCol b.I)).gradeFil (f.toCol b) s

def gradeAt (V : C.Ob) (f : C.Fil γ) (d : Chart W.columnShell A) (s : γ → A) :
    Chart V.columnShell A where
  D b := (d.D (W.colsCol b.I)).gradeFil (f.toColAt b) s

structure GradeLink (f : C.Fil γ) (d : Chart W.columnShell A) (s : γ → A)
    (c : Chart V.columnShell A) : Prop where
  base : f.base = W
  gr : f.gr = V
  filters : d.row.Filters f
  amp_filters {a : W.Col} {b : V.Col} {g}
    (h : f.ColAmp g a b) : (d.D a).Filters g
  same {a : W.Col} {b : V.Col} {g} (h : f.ColAmp g a b) :
    (c.D b).Same ((d.D a).gradeFil g s)

theorem grade_D (f : C.Fil γ) (d : Chart f.base.columnShell A) (s : γ → A)
    (b : f.gr.Col) :
    (d.grade f s).D b = (d.D (f.base.colsCol b.I)).gradeFil (f.toCol b) s := rfl

theorem grade_cols (f : C.Fil γ) (d : Chart f.base.columnShell A) (s : γ → A)
    (ι : Type) [Finite ι] :
    (d.grade f s).D (f.gr.colsCol ι) = (d.D (f.base.colsCol ι)).gradeFil (f.cols ι) s := rfl

@[simp] theorem gradeAt_eq (f : C.Fil γ) (d : Chart f.base.columnShell A) (s : γ → A) :
    d.gradeAt f.gr f s = d.grade f s := by
  simp only [gradeAt, grade, Fil.toColAt_eq]

variable {B : Type*} [AddCommGroup B] [Module ℝ B]

theorem map_grade (f : C.Fil γ) (d : Chart f.base.columnShell A) (s : γ → A)
    (l : A →ₗ[ℝ] B) :
    (d.grade f s).map l = (d.map l).grade f (fun i => l (s i)) := by
  simp only [grade, map, Deg.map_gradeFil]

theorem map_gradeAt (V : C.Ob) (f : C.Fil γ) (d : Chart W.columnShell A) (s : γ → A)
    (l : A →ₗ[ℝ] B) :
    (d.gradeAt V f s).map l = (d.map l).gradeAt V f (fun i => l (s i)) := by
  simp only [gradeAt, map, Deg.map_gradeFil]

end Chart
end OAI.NumberTheory.BSD.RADCOM
