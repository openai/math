module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Arithmetic input on a triple of integer probes

`Saving s` exhibits divisibility savings: each of the three matrices has
a common positive integer divisor; the three divisors can be chosen
pairwise coprime, and their product exceeds (or matches) the archimedean
cost of the first matrix by a factor of at least `exp s`.

We use this *elementary* input in §4 ("Integral probes and the balance
of norms"). The transfer to the places of a number field happens later,
in the proof of `IntegerObstruction`.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Rational

variable {Row Col : Type*}

def Saving (s : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d : Fin 3 → ℕ, (∀ i, 0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c, (d i : ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c : ℝ)| ≤ Real.exp ((∑ i, Real.log (d i : ℝ)) - s))

/-- Also requiring a crude size bound for each matrix, and row support
disjointness for the first vs each of the other probes. -/
def GoodProbe (saving height : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c : ℝ)| ≤ Real.exp (3 * height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c', M 0 r c * M i r c' = 0)

end OAI.NumberTheory.ABC.Rational
