module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TupleLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Raw addition loss for a length function

Unifies aggregates and evaluations definitionally. Total units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} {v : R.Place} (s : Specialization v)
    (len : R.C → ℝ) {ι : Type*} [Fintype ι]

def deficitAt (w : PosReal) (A : R.Bundle) (x : ι → A.Cut) : ℝ :=
  w * R.rank (Finset.univ.sup x).obj - len (s.added w A x).obj

def lossAt (A : R.Bundle) (x : ι → A.Cut) : ℝ :=
  ⨆ w, s.deficitAt len w A x

lemma deficitAt_len (w : PosReal) (A : R.Bundle) (x : ι → A.Cut) :
    s.deficitAt v.len w A x = s.deficit w A x := rfl

lemma deficitAt_eval (e : v.Eval) (w : PosReal) (A : R.Bundle) (x : ι → A.Cut) :
    s.deficitAt e.len w A x = s.evalDeficit e w A x := rfl

lemma lossAt_len (A : R.Bundle) (x : ι → A.Cut) :
    s.lossAt v.len A x = s.loss A x := rfl

lemma lossAt_eval (e : v.Eval) (A : R.Bundle) (x : ι → A.Cut) :
    s.lossAt e.len A x = s.evalLoss e A x := rfl

def FiniteLoss (A : R.Bundle) (x : ι → A.Cut) : Prop :=
  BddAbove (Set.range fun w => s.deficitAt len w A x)

structure ProperLoss [R.Coherent] (A : R.Bundle) (x : ι → A.Cut) : Prop where
  indep : iSupIndep x
  finite : s.FiniteLoss len A x

/-- The loss is attained at width w. -/
def Captured (w : PosReal) (A : R.Bundle) (x : ι → A.Cut) : Prop :=
  ∀ d, s.deficitAt len d A x ≤ s.deficitAt len w A x

variable {s len} {A : R.Bundle} {x : ι → A.Cut} {w : PosReal}

lemma loss_le {c : ℝ} (h : ∀ d, s.deficitAt len d A x ≤ c) : s.lossAt len A x ≤ c :=
  ciSup_le h

lemma FiniteLoss.deficit_le (h : s.FiniteLoss len A x) (w) :
    s.deficitAt len w A x ≤ s.lossAt len A x :=
  le_ciSup h w

lemma Captured.finite (h : s.Captured len w A x) : s.FiniteLoss len A x :=
  ⟨_, Set.forall_mem_range.mpr h⟩

lemma Captured.loss (h : s.Captured len w A x) :
    s.lossAt len A x = s.deficitAt len w A x :=
  le_antisymm (loss_le h) (h.finite.deficit_le _)

/-- Use aggregate lengths or evaluate. -/
inductive _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Focus (v : R.Place) : (R.C → ℝ) → Prop
  | total : v.Focus v.len
  | eval (e : v.Eval) : v.Focus e.len

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
