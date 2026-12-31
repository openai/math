module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.PosReal

/-!
# Addition loss from specialization

Low-level definitions, finite tuple. Parallel `Prism.loss`, etc.; link via
arithmetic prism. Total lengths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} {v : R.Place} (s : Specialization v)
variable {ι : Type*} [Fintype ι]

/-- Sum after specialization. -/
def added (w : PosReal) (A : R.Bundle) (x : ι → A.Cut) : Sb (v.reduce 0 w A.obj) :=
  Finset.univ.sup fun i => s.sp 0 w A (x i)

/-- Deficit in length: specialize-before-adding versus add-before-specializing. -/
def deficit (w : PosReal) (A : R.Bundle) (x : ι → A.Cut) : ℝ :=
  w * R.rank (Finset.univ.sup x).obj - v.len (s.added w A x).obj

/-- Supremum over depth. Used for bounded deficit. -/
def loss (A : R.Bundle) (x : ι → A.Cut) : ℝ := ⨆ w, s.deficit w A x

/-- Deficit at one evaluation. -/
def evalDeficit (e : v.Eval) (w : PosReal) (A : R.Bundle) (x : ι → A.Cut) : ℝ :=
  w * R.rank (Finset.univ.sup x).obj - e.len (s.added w A x).obj

/-- Loss at one evaluation. -/
def evalLoss (e : v.Eval) (A : R.Bundle) (x : ι → A.Cut) : ℝ := ⨆ w, s.evalDeficit e w A x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

