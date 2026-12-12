module

public import Mathlib.Analysis.Complex.Exponential

/-!
# Parameters for the clock construction

Finite quantitative estimates are collected separately from checking them under asymptotic
hypotheses. `Params` contains the inputs to these estimates. In addition to parameters from
the paper (`q` prime, `m` multiplicity, `M` a bound for Seed geometry) it includes a convenient
slack parameter `B`: this can be taken polylogarithmic in `m`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- Parameters for the finite estimates in the high-digit construction. -/
structure Params where
  q : ℕ
  m : ℕ
  M : ℝ
  /-- Slack parameter, also the number of chunks (indexed by `Fin B`). -/
  B : ℕ
  q_lower : 1000000 ≤ q
  B_lower : q ≤ B
  m_lower : B ^ 500 ≤ m
  M_lower : 1000 * (q : ℝ) ≤ M
  m_upper : (m : ℝ) ≤ Real.exp B
  M_upper : M ≤ Real.exp B

namespace Params

variable (p : Params)

/-- The order of the Hermite interpolation in the bit identity. -/
def k : ℕ := 4 * p.m * p.B

/-- Number of scaled slots. -/
def d : ℕ := 2 * p.m * p.B

/-- Lower threshold on slope (displacement per multiplication). -/
def a : ℝ := 1 / (10 * (p.q : ℝ) * p.k)

/-- Upper threshold on slope (displacement per multiplication). -/
def b : ℝ := 10 / ((p.q : ℝ) * p.k)

/-- Distance to low residue site. -/
def V : ℝ := ((p.m : ℝ) * p.M) ^ 40

/-- Wall height. -/
def Z : ℝ := ((p.m : ℝ) * p.M) ^ 60

/-- Depth chosen for `γ`, which generates the `r`-th power of the prime over `q`. -/
def r : ℕ := p.B ^ 400

/-- Birth tolerance assigned to one job. -/
def tol : ℝ := Real.exp (-((p.B : ℝ) ^ 40))

/-- Shorthand to pass all lower bounds to `scl`. -/
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩

/-- Shorthand to pass all bounds to `scl`. -/
theorem bounds :
    (1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M) ∧
    ((p.m : ℝ) ≤ Real.exp p.B ∧ p.M ≤ Real.exp p.B) :=
  ⟨p.lower, p.m_upper, p.M_upper⟩

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
