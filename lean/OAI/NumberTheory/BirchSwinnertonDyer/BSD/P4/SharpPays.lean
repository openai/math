module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Winding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops

/-!
# Sharper and two-ended fees

Transport of a word viewed by a single sensor prime.
Compare the coarser, one-ended, primary fee (`Pays`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Common

def ArchPays (E : Seam) (P : Pole) : Prop :=
  GaussConstant E ∨
  ∃ s b : ℝ, 0 ≤ s ∧ 0 ≤ b ∧ HasSpan E s ∧ (∀ t, E t ≤ b) ∧ (b*s) • Pole.H ≤ P

def DiskPays (p : Nat.Primes) (X : Coeff) (E : Seam) (P : Pole) : Prop :=
  ∃ (m : ℕ) (b : ℝ), 0 ≤ b ∧ Winding E p m ∧ (∀ t, E t ≤ b) ∧
    diskCharge p m (X.localRep p).fee b • Pole.atBase (.finite (ratPlace p)) ≤ P

def AwayPays (p q : Nat.Primes) (X : Coeff) (E : Seam) (P : Pole) : Prop :=
  SingleWinding E q ∧ (∀ g ∈ localInertia ℚ_[q], (X.atPrime q p).act g = 1) ∨
  ∃ (m : ℕ) (b C : ℝ), 0 ≤ b ∧ Winding E q m ∧ (∀ t, E t ≤ b) ∧ 0 ≤ C ∧
    (∀ u > C, ∀ g ∈ localUpper ℚ_[q] u, (X.atPrime q p).act g = 1) ∧
    (b * (m+C) * Real.log q) • Pole.atBase (.finite (ratPlace q)) ≤ P

/-- Accept an orientation for payment **independently at each place**.
Both `P` and `Q` are pins; neither need be restricted to the places it pays for. -/
structure SharpPays (p : Nat.Primes) (X : Coeff) (E : Seam) (P Q : Pole) : Prop where
  first : 0 ≤ P
  second : 0 ≤ Q
  first_pin : P.IsPin
  second_pin : Q.IsPin
  arch : ArchPays E P ∨ ArchPays E.transpose Q
  disk : DiskPays p X E P ∨ DiskPays p X E.transpose Q
  away : ∀ q, p ≠ q → AwayPays p q X E P ∨ AwayPays p q X E.transpose Q

lemma SharpPays.transpose {p : Nat.Primes} {X : Coeff} {E : Seam} {P Q : Pole}
    (h : SharpPays p X E P Q) :
    SharpPays p X E.transpose Q P where
  first := h.second
  second := h.first
  first_pin := h.second_pin
  second_pin := h.first_pin
  arch := by rw [Seam.transpose_transpose]; exact h.arch.symm
  disk := by rw [Seam.transpose_transpose]; exact h.disk.symm
  away q hq := by rw [Seam.transpose_transpose]; exact (h.away q hq).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
