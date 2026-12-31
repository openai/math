module

public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.UFrame.Real
public import OAI.Analysis.Langlands.Scale

/-! Scalar sequences and windows for arithmetic geometry. -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open NumberTheory.Langlands

/-- Power trace test sequence. Set zero at excluded primes; value at
exponent zero unused. -/
abbrev Seq (K : Type) := Nat.Primes → ℕ → K

/-- Prime power log-time. -/
def tau (p : Nat.Primes) (j : ℕ) : ℝ :=
  j * PNT.primes.L p

/-- Mass on a finite set of primes. -/
def mass (s : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ s, PNT.primes.L p / (p : ℕ)

/-- Closed interval, for use in the arithmetic statements. -/
def band (a b : ℝ) : Finset Nat.Primes :=
  PNT.primes.window (Set.Icc a b)

theorem mem_band {a b : ℝ} {p : Nat.Primes} :
    p ∈ band a b ↔ PNT.primes.L p ∈ Set.Icc a b :=
  PNT.primes.mem_window (bddAbove_Icc)

/-- Cyclotomic twist of test sequence (positive exponent multiplies). -/
def twisted {K : Type} [Field K] (d : ℤ) (s : Seq K) : Seq K :=
  fun p j ↦ (((p : ℕ) : K) ^ j) ^ d * s p j

/-- Algebraic shape. -/
def PowerSum {K : Type} [Field K] (s : Seq K) : Prop :=
  ∀ p : Nat.Primes, ∃ (L : Type) (_ : Field L) (f : K →+* L)
    (d : ℕ) (α : Fin d → L) (r : ℚ),
    ∀ j : ℕ, 0 < j → f (s p j) = (r : L) * ∑ i : Fin d, α i ^ j

/-- Positive-exponent power test in range T. -/
def InRange (T : ℝ) (p : Nat.Primes) (j : ℕ) : Prop :=
  0 < j ∧ tau p j ≤ T

/-- Very slow scale. We aim for subpower losses here in the height theorem. -/
def slow (T : ℝ) : ℝ :=
  Real.log (Real.log (Real.log (Real.log (Real.log T))))

end OAI.ArithmeticGeometry.Langlands.Pack
