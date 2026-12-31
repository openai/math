module

public import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Bright families of BT points

A family is bright if it can be approximated in uniform distance by a
sequence of operations:

* start with luminous families and 0;
* shift by a fixed real number;
* take a join of constant resulting rank.

We phrase this as an elimination principle. Proving brightness will be
how we justify approximating a moving flag *uniformly* by a finite number
of window tests in later applications.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

universe u v
variable {Z : Type u} {X : Type v} [Lattice X] [Ranked X] [BT X]

/-- The test predicate in the elimination principle. -/
structure Tint (o : X) (P : (Z → X) → Prop) : Prop where
  base : P (fun _ => o)
  shift {f} : P f → ∀ t, P (fun z => shift (f z) t)
  join {f g} : P f → P g → (∀ z z', rk (f z ⊔ g z) = rk (f z' ⊔ g z')) →
    P (fun z => f z ⊔ g z)

def Shines (P : (Z → X) → Prop) (q : Z → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f, P f ∧ ∀ z, d₂ (f z) (q z) ≤ ε

end OAI.NumberTheory.Langlands.ArithmeticShtukas
