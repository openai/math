module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-!
# Budget and height parameters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

/-- Initial normalized budget. -/
def budget (s : Scale q P) : ℝ := (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60

/-- Height allowance for each new signal. -/
def height (s : Scale q P) (d : ℕ) (C : ℝ) : ℝ :=
  s.m * (log q / d) + C * √(log s.m)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
