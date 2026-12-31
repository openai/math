module

public import OAI.NumberTheory.Langlands.PrimeDefs
public import OAI.NumberTheory.Langlands.ExplicitArchDefs

/-!
# Explicit formula: local side

P1 §27 Definition uni:definition. The sign convention throughout is that of P1
and P3: poles positive. `ExplicitData.trace` is the complete bidirectional expression.
We use rational primes (also when arising from Euler data over another field).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Complex
open scoped ComplexConjugate

/-- Coefficients at (rational) prime powers, log absolute conductor, and two
multisets of real-factor shifts (with positive and negative signed multiplicity
respectively). -/
structure ExplicitData where
  coeff : Nat.Primes × ℕ+ → ℂ
  logQ : ℝ
  pos : Multiset ℂ
  neg : Multiset ℂ

namespace ExplicitData

variable (D : ExplicitData)

/-- Sum over real gamma shifts, with signed multiplicities. -/
def shiftSum (f : ℂ → ℂ) : ℂ := (D.pos.map f).sum - (D.neg.map f).sum

/-- Positive-time prime term with `1 / sqrt (p^j)` normalization. -/
def primeTerm (h : ℝ → ℂ) (m : Nat.Primes × ℕ+) : ℂ :=
  primeWeight m * D.coeff m * h (primeTime m)

/-- Positive-time half of the explicit formula (subtraction included).
Used at least on smooth compactly supported tests. -/
def half (h : ℝ → ℂ) : ℂ :=
  (∑' m, D.primeTerm h m) - (D.logQ : ℂ) / 2 * h 0 +
    D.shiftSum (fun μ ↦ archDist μ h)

/-- Local side of the explicit formula; hermitian. -/
def trace (h : ℝ → ℂ) : ℂ :=
  D.half h + conj (D.half (fun x ↦ conj (h (-x))))

end ExplicitData
end OAI.NumberTheory.Langlands
