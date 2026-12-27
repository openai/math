module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Density among rational primes
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec

open Filter Topology

/-- Natural density among primes. -/
def HasPrimeDensity (s : Set Nat.Primes) (r : ℝ) : Prop :=
  Tendsto (fun n : ℕ =>
    ((s ∩ {p | p.val ≤ n}).ncard : ℝ) / {p : Nat.Primes | p.val ≤ n}.ncard)
    atTop (𝓝 r)

/-- Relative to the first argument, required to have positive density. -/
def HasConditionalDensity (s event : Set Nat.Primes) (r : ℝ) : Prop :=
  ∃ d > 0, HasPrimeDensity s d ∧ HasPrimeDensity (s ∩ event) (d * r)

/-- A lift of arithmetic Frobenius at some place above p. -/
def ArithFrob (p : Nat.Primes) (σ : Abelian.Galois ℚ) : Prop :=
  ∃ v : Abelian.FinitePrime ℚ, p.val ∣ Abelian.q v ∧
    ∃ w : Abelian.Prolong v, w.Arithmetic σ

/-- Up to finitely many primes, a Chebotarev set. The clopen comes
from a finite quotient; off ramification there,
membership is a test on the Frobenius conjugacy class. -/
def IsChebotarev (s : Set Nat.Primes) : Prop :=
  ∃ S : Set (Abelian.Galois ℚ),
    IsClopen S ∧
    (∀ g, ∀ h ∈ S, g * h * g⁻¹ ∈ S) ∧
    ∀ᶠ p in cofinite, ∀ σ, ArithFrob p σ → (σ ∈ S ↔ p ∈ s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
