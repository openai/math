module
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace
public import OAI.NumberTheory.BSD.RADCOM.ST.Full

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

/-- No eventual lower bound >1 for the weighted squared trace sum
in open unit log windows. Formulated with finite subsums. -/
def RankinBound (a : Nat.Primes → ℤ) : Prop :=
  ∀ c : ℝ, 1 < c → ¬ ∀ᶠ n : ℕ in atTop, ∃ s : Finset Nat.Primes,
    (∀ p ∈ s, logPrime p ∈ Ioo (n : ℝ) (n + 1)) ∧
    c ≤ ∑ p ∈ s, logPrime p * ((a p : ℝ) / p.val) ^ 2

namespace ST

/-- Preliminary joint-density lemma. -/
def Density : Prop :=
  ∀ {G : QGroup} {H : Subgroup (Z G)}, IsClosed (H : Set (Z G)) →
    (∀ t, ∃ z ∈ H, Z.t z = t) →
    (∀ F : QGroup, (∀ z ∈ H, (Z.g z : ℍ) ∈ F) → G ≤ F) →
    (∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, Z.t z = logPrime p ∧
      ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a) →
    H = ⊤

/-- Shape conclusion after Haar law. -/
def Shape.{u} : Prop :=
  ∀ {B : EvalBase.{u}} {G : QGroup} (R : Rotation B G) (a : Nat.Primes → ℤ),
    R.Haar → R.Trace a → RankinBound a → G.Full

end ST

end OAI.NumberTheory.BSD.RADCOM
