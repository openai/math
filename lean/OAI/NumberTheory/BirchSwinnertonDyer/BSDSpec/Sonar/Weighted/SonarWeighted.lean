module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Weighted

open Abelian Filter

def H (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)

def F (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∑ k ∈ Finset.range (n+1), t^k / k.factorial

def W (n : ℕ) (a u : ℝ) : ℝ :=
  if a*u ≤ 8*(n : ℝ) then F n (a*u) else 0

variable {K : Type} [Field K] [NumberField K] (A : Points K)

/-- Weighted product from ordinary counts. -/
def ordinary (n : ℕ) (a : ℝ) : ℝ :=
  ∏ᶠ v, A.normalized v 1 ^ W n a (Real.log (q v))

/-- Version using also the counts over quadratic residue field extensions. -/
def two (n : ℕ) (a : ℝ) : ℝ :=
  ordinary A n a *
    ∏ᶠ v, A.normalized v 2 ^
      ((W n a (2 * Real.log (q v)) - W n a (Real.log (q v))) / 2)

/-- Exponential accuracy; t correction to the log constant. -/
def Estimate (P : ℕ → ℝ → ℝ) (t : ℝ) (r : ℕ) (c a : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    |Real.log (P n a) - (r * (H n - Real.log a) + t - Real.log c)| ≤
      C * Real.exp (-δ * n)

/-- Characterization of analytic continuation with prescribed leading term. -/
structure Criterion (P : ℕ → ℝ → ℝ) (t : ℝ) : Prop where
  estimate (r : ℕ) (c : ℝ) : 0 < c → A.euler.HasLeading r c →
    ∀ a, 1 ≤ a → Estimate P t r c a
  converse (r : ℕ) (c : ℝ) : 0 < c →
    (∀ b : ℝ, ∃ a, 1 ≤ a ∧ b ≤ a ∧ Estimate P t r c a) → A.euler.HasLeading r c

structure Result (P : ℕ → ℝ → ℝ) (t : ℝ) : Prop where
  positive (n a) : 1 ≤ a → 0 < P n a
  criterion : Criterion A P t
  /-- The estimate with arithmetic constants. -/
  formula (a) : 1 ≤ a → Estimate P t A.rank A.B a
  rounding (a) : 1 ≤ a →
    ∀ᶠ n : ℕ in atTop, |(n : ℝ) * Real.log (P n a / P (n-1) a) - A.rank| < 1/2

def Goal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Points K), A.IsAV →
    (∀ R : ℝ, {v : FinitePrime K | Real.log (q v) ≤ R}.Finite) ∧
    Result A (ordinary A) ((A.tau : ℝ) / 2 * Real.log 2) ∧
    Result A (two A) 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Weighted
