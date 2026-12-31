module

public import OAI.NumberTheory.Langlands.RepeatGate
public import OAI.Probability.Langlands.ProbabilityDefs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Slot API for local extraction

Patterns in a local metric system subject to approximate finite constraints.
Used on pure local metric systems. Gate action via repetition.

For fixed finitely many slot counts and Euclidean labels, we want such patterns
with arbitrarily small tolerance, eventually as slot bits through powers of four,
even after requesting boundedly many gates (per slot count). Gate requests can
depend on number of bits.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Slot

open NumberTheory.Langlands

open Filter ProbabilityTheory

abbrev Bits (L k : ℕ) := Fin k → Fin L → Bool

def unroll (L k l : ℕ) : Bits L (k+l) ≃ Bits L k × Bits L l :=
  (Equiv.arrowCongr finSumFinEquiv.symm (.refl _)).trans (Equiv.sumArrowEquivProdArrow ..)

abbrev Gates (L : ℕ) := ∀ k, Finset (MatIso (Bits L k) (Bits L k))

variable {C : Ac.{0}} [Tensor C] [Rows C]
  (S : LMS C) (E : Type)

/-- Collection of points supported on grids of variable slot widths.
The battery rank need not be one. -/
structure Cloud (L : ℕ) where
  A : Row C
  center : S A
  x (k : ℕ) (y : E) : S (A.reps (Bits L k))

variable {S E} [QLinear C] {L : ℕ}

namespace Cloud

open Probability.Langlands

variable (c : Cloud S E L)

def right (k l : ℕ) (z : E) : S (c.A.reps (Bits L k × Bits L l)) :=
  S.tile (Bits L k) (c.x l z)

def left (k l : ℕ) (y : E) : S (c.A.reps (Bits L k × Bits L l)) :=
  S.gate (.ofEquiv (Equiv.prodComm ..)) (c.right l k y)

def both (k l : ℕ) (y : E) : S (c.A.reps (Bits L k × Bits L l)) :=
  S.gate (.ofEquiv (unroll ..)) (c.x (k+l) y)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Good (Y : Finset E) (strikes : Finset ℝ) (m : ℕ) (ε : ℝ) (G : Gates L) : Prop where
  radius {k : ℕ} {y} : k ≤ m → y ∈ Y →
    |dist (c.x k y) (S.rep _ c.center) ^ 2 - k * ‖y‖ ^ 2| ≤ ε
  horiz {k : ℕ} {y z} : k ≤ m → y ∈ Y → z ∈ Y →
    |dist (c.x k y) (c.x k z) ^ 2 - k * ‖y - z‖ ^ 2| ≤ ε
  disjoint {k l : ℕ} {y z} : k+l ≤ m → y ∈ Y → z ∈ Y →
    |dist (c.left k l y) (c.right k l z) ^ 2 - (k * ‖y‖ ^ 2 + l * ‖z‖ ^ 2)| ≤ ε
  merge {k l : ℕ} {y} : k+l ≤ m → y ∈ Y → (1/2 : ℝ) • y ∈ Y →
    dist (c.both k l ((1/2 : ℝ) • y))
      (interp (c.left k l y) (c.right k l y) (1/2)) ≤ ε
  gaussian {k : ℕ} {y t} : k+k ≤ m → y ∈ Y → t ∈ strikes →
    |gap (c.right k k y) (shift (c.left k k y) t) -
      callPayoff (gaussianReal 0 (2 * k * ‖y‖ ^ 2 : ℝ).toNNReal) t| ≤ ε
  gate {k : ℕ} {y g} : k ≤ m → y ∈ Y → g ∈ G k →
    dist (c.x k y) (S.gate g (c.x k y)) ≤ ε

end Cloud

variable (S E) [NormedAddCommGroup E] [NormedSpace ℝ E]

def Supply : Prop :=
  ∀ Y strikes m ε, 0 < ε → ∀ b, ∀ᶠ n : ℕ in atTop,
    ∀ G : Gates (4^n), (∀ k, (G k).card ≤ b) →
      ∃ c : Cloud S E (4^n), c.Good Y strikes m ε G

end OAI.ArithmeticGeometry.Langlands.LAND.Slot
