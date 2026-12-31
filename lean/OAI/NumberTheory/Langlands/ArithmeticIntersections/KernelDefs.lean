module

public import OAI.NumberTheory.Langlands.PrimeDefs
public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Kernels of prime distributions

P1 scalar:kernel and modes:primeformula, time form. `a` is the pole coefficient (typically
0 or 1); `b` the prime coefficients (ignored on the omitted set `S`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open MeasureTheory
open scoped ComplexConjugate ContDiff Real

/-- Pole term on a compactly supported test. -/
def pole (f : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, ((Real.exp (x / 2) + Real.exp (-x / 2) : ℝ) : ℂ) * f x

open scoped Classical in
/-- The kernel `k`, as a functional on compactly supported tests. -/
def timeKernel (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ)
    (f : ℝ → ℂ) : ℂ :=
  a * pole f - ∑' m : Nat.Primes × ℕ+,
    if m.1 ∈ S then 0 else (primeWeight m : ℂ) *
      (b m * f (primeTime m) + conj (b m) * f (-primeTime m))

/-- `μ - r dt` agrees with the prime distribution; this predicate is used with
polynomial growth and continuity for the density, and temperate growth for the measure,
so describes a tempered signed measure (in the locally finite sense). Testing on `F₊ f`
for smooth compactly supported `f` gives exactly the prescription on Schwartz functions
with compactly supported Fourier transform. -/
def RepresentsKernel (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ)
    (μ : Measure ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫ t, angFT f t ∂μ) - (∫ t, angFT f t * r t) =
      2 * (π : ℝ) * timeKernel S a b f

end OAI.NumberTheory.Langlands.ArithmeticIntersections
