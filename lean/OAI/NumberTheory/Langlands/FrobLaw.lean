module

public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Frobenius laws
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Field K] [NumberField K]

/-- Rational primes ramified in K. -/
def ramPrimes : Set Nat.Primes :=
  {p | ∃ v : FinPlace K, v.p = p ∧ v.ramIdx ℚ ≠ 1}

lemma notMem_ramPrimes (p : Nat.Primes) :
    p ∉ ramPrimes K ↔ ∀ v : FinPlace K, v.p = p → v.ramIdx ℚ = 1 := by
  simp [ramPrimes]

variable [IsGalois ℚ K]

/-- Law of arithmetic Frobenius at a uniformly chosen prime above p. Used for p
unramified; defined using fixed choices even in the presence of ramification. -/
def frobLaw (p : Nat.Primes) : Measure Gal(K/ℚ) :=
  (Nat.card (AbovePrime K p) : ℝ≥0∞)⁻¹ •
    ∑ v : AbovePrime K p, Measure.dirac (v.val.arFrob ℚ)

end OAI.NumberTheory.Langlands
