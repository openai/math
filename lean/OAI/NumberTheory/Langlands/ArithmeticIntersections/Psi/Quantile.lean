module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi

/-!
# Statistical cost

The mean-one exponential quantile pairing in upper-tail form, and
interface to estimates via affine prices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi

variable {X : Type}

/-- Tail mass. -/
def tail (π Y : X → ℝ) (t : ℝ) :=
  ∑ᶠ i, if t < Y i then π i else 0

/-- Pairing with an exponential, via upper tails.
For nonnegative `Y` on a finite probability space. -/
def quantile (π Y : X → ℝ) :=
  ∫ t in Set.Ioi (0 : ℝ), tail π Y t * (1 - Real.log (tail π Y t))

/-- An upper bound on the quantile pairing via approximate duals. -/
def Bid (π Y : X → ℝ) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b, (∀ i, 0 ≤ b i) ∧ charge Y b + (∑ᶠ i, π i * b i) ≤ T + ε

/-- We only require one direction: the dual costs can be pushed
down to the quantile cost up to arbitrarily small error. -/
class QuantileLaw : Prop where
  bid_quantile {X : Type} [Finite X] {π Y : X → ℝ} :
    (∀ i, 0 ≤ π i) → ∑ᶠ i, π i = (1 : ℝ) → (∀ i, 0 ≤ Y i) →
      Bid π Y (quantile π Y)

export QuantileLaw (bid_quantile)
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi
