module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.StatementsDensity


@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model

open Filter

/-- Correctable error threshold; strict. -/
def delta (g : ℕ) : ℝ :=
  1 / (8 * (max 1 g : ℝ)^2)

/-- Allowed readings. -/
def accepts (T : Target) (p : ℕ) (x : ℚ) : Prop :=
  x = T.raw p ∨ x = T.scale p

def freq (S : Set Nat.Primes) (n : ℕ) : ℝ :=
  ((S ∩ {p | p.val ≤ n}).ncard : ℝ) / {p : Nat.Primes | p.val ≤ n}.ncard

/-- Stream agreement hypothesis. Among primes, the misses have
upper natural density strictly less than the threshold.

The stream is indexed by *all* naturals. Values at nonprimes
are unconstrained. -/
def Reads (T : Target) (stream : ℕ → ℚ) : Prop :=
  ∃ d < delta T.g, ∀ᶠ n in atTop, freq {p | ¬ accepts T p (stream p)} n ≤ d

def prefixList (stream : ℕ → ℚ) (n : ℕ) : List ℚ :=
  (List.range n).map stream

def disagreement (T U : Target) : Set Nat.Primes :=
  {p | ¬ ∃ x, accepts T p x ∧ accepts U p x}

/-- Separation in primes, allowing mixed normalizations. -/
def Separation : Prop :=
  ∀ T U : Target, ¬ T.A.Isogenous U.A →
    ∃ d, HasPrimeDensity (disagreement T U) d ∧ 2 * delta T.g ≤ d ∧ (T.g ≠ U.g → d = 1)

def Ambiguous (T U : Target) (d : ℝ) : Prop :=
  ∃ stream : ℕ → ℚ,
    (∀ p : Nat.Primes, stream p = T.raw p ∨ stream p = U.raw p) ∧
    HasPrimeDensity {p | stream p ≠ T.raw p} d ∧
    HasPrimeDensity {p | stream p ≠ U.raw p} d

/-- Sharp for powers of two, even with raw counts only. -/
def Sharpness : Prop :=
  ∀ m : ℕ, ∃ T U : Target, ¬ T.A.Isogenous U.A ∧ T.g = 2^m ∧ U.g = 2^m ∧
    HasPrimeDensity {p | T.raw p ≠ U.raw p} (2 * delta (2^m)) ∧
    Ambiguous T U (delta (2^m))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
