module

public import OAI.NumberTheory.BSD.Curve
public import OAI.NumberTheory.BSD.LogPrime

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD

/-- The point-count trace on the chosen integral model.
Only used as a Frobenius trace at good primes. -/
def frobTrace (E : Geo) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - (Nat.card (E.over (ZMod p.val)).toAffine.Point : ℤ)

/-- Power traces in unitary normalization, starting at power zero. -/
def frobPower (E : Geo) (p : Nat.Primes) : ℕ → ℝ
  | 0 => 2
  | 1 => frobTrace E p / Real.sqrt p.val
  | j+2 => frobTrace E p / Real.sqrt p.val * frobPower E p (j+1) - frobPower E p j

/-- Time of a prime power. -/
def ppTime (p : Nat.Primes) (j : ℕ) : ℝ := j * logp p

def ppWeight (p : Nat.Primes) (j : ℕ) : ℝ := logp p * Real.exp (-ppTime p j / 2)

theorem logp_le_ppTime (p : Nat.Primes) {j : ℕ} (hj : 1 ≤ j) : logp p ≤ ppTime p j :=
  le_mul_of_one_le_left (logp_pos _).le (by exact_mod_cast hj)

theorem ppTime_pos (p : Nat.Primes) {j : ℕ} (hj : 1 ≤ j) : 0 < ppTime p j :=
  (logp_pos _).trans_le (logp_le_ppTime p hj)

theorem ppWeight_pos (p : Nat.Primes) (j : ℕ) : 0 < ppWeight p j :=
  mul_pos (logp_pos _) (Real.exp_pos _)

/-- Sum over primes and their squares with ramp test function, NO discount. -/
def rampSum (s : Finset Nat.Primes) (b : Nat.Primes → ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ s, ∑ j ∈ ({1,2} : Finset ℕ), ppWeight p j * b p j * max (x - ppTime p j) 0

/-- Analytic inputs for curve `E` and multiplicity `a`. -/
structure AnalyticInput (E : Geo) (a : ℕ) : Prop where
  second (B : ℝ) :
    ∃ Y, B < Y ∧ ∀ t < Y,
      (∑ p ∈ primesOC t Y, primeMass p * ((frobTrace E p : ℝ)^2 / p.val - 3/2)) ≤ 0
  rampE :
    ∃ S₀ ∈ (cofinite : Filter Nat.Primes), ∀ S ⊆ S₀, S ∈ cofinite →
      ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ s : Finset Nat.Primes,
        (∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) →
        |rampSum s (frobPower E) x - (-(a : ℝ)*x^2/2 + c*x)| ≤ C
  rampZ (S : Set Nat.Primes) (h : S ∈ cofinite) :
    ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ s : Finset Nat.Primes,
      (∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) →
      |rampSum s (fun _ _ => 1) x - (4*(Real.exp (x/2) + Real.exp (-x/2)) + c*x)| ≤ C

end OAI.NumberTheory.BSD
