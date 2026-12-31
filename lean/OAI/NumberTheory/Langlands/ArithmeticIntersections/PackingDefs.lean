module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelDefs

/-!
# Packed inequalities for the signed-measure construction

P1 scalar:packing and the proof of modes:signed. We use a weighted version with an
ℓ² error, which follows from the same argument in the applications by homogeneity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Set

/-- Rectangular pulse, of length `u` and exponential slope `r`. -/
def pulse (r u : ℝ) : ℝ → ℝ :=
  (Icc 0 u).indicator (fun x => Real.exp (r * x))

/-- Autocorrelation of the pulse. -/
def pulseCorr (r u s : ℝ) : ℝ :=
  ∫ x : ℝ, pulse r u x * pulse r u (x + s)

/-- The continuous function `k * q` tested on differences of shifts. -/
def pulseK (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ) (r u x : ℝ) : ℂ :=
  timeKernel S a b (fun y => pulseCorr r u (x - y))

/-- Lower bound at packed sets. -/
def PackedAt (u C : ℝ) (K : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x c : Fin n → ℝ),
    (∀ i, 0 ≤ c i) → (∀ i j, i ≠ j → u < |x i - x j|) →
    -C * ∑ i, (c i) ^ 2 ≤ ∑ i, ∑ j, c i * c j * K (x i - x j)

/-- Packing bound in the scalar case, for specified pulse parameters. -/
def ScalarPacked (S : Set Nat.Primes) (r u : ℝ) : Prop :=
  ∃ C, PackedAt u C (fun x => (pulseK S 1 1 r u x).re)

/-- Packing bound in a general mode, obtained via modulations on the energy side. -/
def MixedPacked (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ) (r u : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ ξ : ℝ,
    PackedAt u C (fun x => (pulseK S 1 1 r u x).re +
      δ * (Complex.exp (-Complex.I * ξ * x) * pulseK S a b r u x).re)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
