module

public import OAI.NumberTheory.Langlands.PrimeDefs
public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Spectral and local descriptions of a distribution for the recurrence argument

Predicates only use `E` on smooth test functions; its values elsewhere are ignored.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Explicit

open Analysis.Langlands

open Complex MeasureTheory Set
open scoped ContDiff ComplexConjugate

/-- Finite exponential polynomial term acting on a test. Pair order: exponent, coefficient. -/
def polarTerm (p : Multiset (ℂ × ℂ)) (h : ℝ → ℂ) : ℂ :=
  (p.map (fun z ↦ z.2 * laplace h z.1)).sum

/-- P1 §27 format E=A+S. Polynomial growth of the spectrum is phrased
as weighted absolute summability. -/
structure IsSpectral (E : (ℝ → ℂ) → ℂ) : Prop where
  hermitian (h : ℝ → ℂ) : ContDiff ℝ ∞ h → HasCompactSupport h →
    E h = conj (E (fun x ↦ conj (h (-x))))
  expansion :
    ∃ (p : Multiset (ℂ × ℂ)) (w : ℝ → ℂ),
      (∃ n : ℕ, Summable (fun t ↦ ‖w t‖ / (1 + |t|)^n)) ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        E h = polarTerm p h + ∑' t, w t * angFT h t

/-- Uniformly bounded prime coefficients. -/
def BddCoeffs (b : Nat.Primes × ℕ+ → ℂ) : Prop := ∃ C : ℝ, ∀ m, ‖b m‖ ≤ C

/-- On positive times the remainder is dominated by an atomless measure finite
on all tails. -/
def HasPrimeCoeffs (E : (ℝ → ℂ) → ℂ) (b : Nat.Primes × ℕ+ → ℂ) : Prop :=
  ∃ ν : Measure ℝ,
    (∀ x : ℝ, 0 < x → ν {x} = 0) ∧
    (∀ x : ℝ, 0 < x → ν (Ici x) < ⊤) ∧
    ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      tsupport h ⊆ Ioi 0 →
        ‖E h - ∑' m, primeWeight m * b m * h (primeTime m)‖ ≤ ∫ x, ‖h x‖ ∂ν

end OAI.NumberTheory.Langlands.Explicit
