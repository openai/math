module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity

/-!
# Debt of imposing a coherent constraint

Core of the penalty estimate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Debt ≤ c for imposing constraint L on U: there is a feasible
subobject V with χ loss at most c. In applications U is neutral,
so loss is necessarily nonnegative (ν≥0). The largest feasible
subobject U∩L need *not* give the best loss. -/
def Owes (R : Arith) (ν : ℝ) {X : R.C} (U L : Sb X) (c : ℝ) : Prop :=
  ∃ V : Sb X, V ≤ U ∧ V ≤ L ∧ R.chi ν U.obj - R.chi ν V.obj ≤ c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
