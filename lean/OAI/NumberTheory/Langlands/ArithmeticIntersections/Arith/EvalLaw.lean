module

public import OAI.NumberTheory.Langlands.NAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
public import OAI.NumberTheory.Langlands.Law.Realizable

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Law

variable (R : Arith)

namespace Place

variable {R} (v : R.Place)

/-- A length respecting pointwise order at evaluations.
Covers individual evaluations, positive combinations, limits, integrals. -/
def EvalPositive (l : Length v.Tors ℝ) : Prop :=
  ∀ ⦃X Y⦄, (∀ e : v.Eval, e.length X ≤ e.length Y) → l X ≤ l Y

theorem Eval.evalPositive (e : v.Eval) : v.EvalPositive e.length :=
  fun _ _ h => h e

variable [NeutralTensor R]

/-- Neutral action on local torsion. -/
abbrev nTors : ActionA v.Tors R.N :=
  v.torsAction.restrict R.nObjT

end Place

variable [NeutralTensor R]

/-- Comparison with neutral laws for evaluations on local torsion. -/
def EvalComparison : Prop :=
  ∀ (v : R.Place) (l : Length v.Tors ℝ), v.EvalPositive l →
    Realizable (internal v.nTors l.rk)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
