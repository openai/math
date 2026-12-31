module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Metric axioms

`[Coherent R]` supplies the metric assumptions of Definition `amb:cuts`.
Also visibility, density and trimming.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- Standing metric axioms. -/
class Coherent (R : Arith) : Prop extends LengthComplete R.G where
  bounded (A : R.Bundle) : ∃ c : ℝ, ∀ X : A.Cut, A.d X ≤ c
  usc (A : R.Bundle) : UpperSemicontinuous A.d

variable {R : Arith}

/-- Generic subquotient of bundle (or equivalently of coherent). -/
def Generated (P : R.G) : Prop := ∃ (A : R.Bundle) (X : A.Cut) (p : Mor X.obj P), p.Epic

class Trimmed (R : Arith) : Prop where
  generated : ∀ P : R.G, Generated P

class IsDense (R : Arith) : Prop where
  dense : ∀ A : R.Bundle, Dense {X | A.Rational X}

namespace Bundle

variable (A : R.Bundle)

def visible : Set A.Cut := closure {X | A.Rational X}

def Visible (X : A.Cut) : Prop := X ∈ A.visible

variable {A} in
theorem Rational.visible {X : A.Cut} (hx : A.Rational X) : A.Visible X :=
  subset_closure (s := {X | A.Rational X}) hx

theorem dense [IsDense R] : Dense {X | A.Rational X} := IsDense.dense A

theorem visible_of_dense [IsDense R] (X : A.Cut) : A.Visible X := A.dense X

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
