module

public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.ContactIdeal
public import OAI.NumberTheory.Langlands.GField.Qi

/-!
# Anchor for the place at infinity

Paper 2 `fc:O10:infinity`. Ignore atom times, which are countable
and hence do not see the continuous summands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections.Arith _root_.MeasureTheory GField

/-- Times supporting the prime terms in the intensity. -/
def TimeGroup.primeTimes : Set ℝ :=
  {t | ∃ p : Nat.Primes, ∃ j : ℤ, t = j * logPrime p}

/-- Away from prime times. -/
def TimeGroup.archSet (G : Type) : Set (TimeGroup G) :=
  {z | z.1.toAdd ∉ primeTimes}

namespace Base

variable (B : Base)

/-- Anchoring the negative shifts at infinity by a positive continuous weight,
with mean one on the archimedean term. -/
def Anchored (v : B.R.Place) : Prop :=
  v.weight = 1 ∧
  ∃ b : TimeGroup qi.G → ℝ, Continuous b ∧ 0 ≤ b ∧ (∀ z, z ≠ 1 → 0 < b z) ∧
    let c := (TimeGroup.archSet _).indicator b
    let m := B.artin qi
    Integrable c m.intensity ∧
      (∫ z, c z ∂m.intensity) = 1 ∧
      ∀ s : ℝ, 0 ≤ s → v.path (-s) = (m.contactIdeal (s • c)).form

/-- Implementation of `B.infinity`. -/
def anchorPlace : B.R.Place :=
  have : Nonempty B.R.Place := ⟨B.prime ⟨2, Nat.prime_two⟩⟩
  Classical.epsilon B.Anchored

end Base
end OAI.NumberTheory.Langlands
