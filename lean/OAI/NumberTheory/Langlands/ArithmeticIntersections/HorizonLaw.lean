module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# The horizon law

Prime average condition of Paper 1 `transfer:phase`. Also used in other limits
of local excesses. Here we allow scaled measures for flexibility; typically
input measures are probability laws at retained primes and zero at omitted primes.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open TimeGroup

/-- Horizon weight of a rational prime. -/
def deltaPrime (p : Nat.Primes) : ℝ := logPrime p / (p : ℕ)

variable {G : Type*} [MeasurableSpace G]

/-- Testing prime motions after shifting time coordinates. The sum has only
finitely many nonzero terms when `f` has compact support. -/
def horizonSum (ν : Nat.Primes → Measure G) (f : TimeGroup G → ℝ) (y : ℝ) : ℝ :=
  ∑' p, deltaPrime p * ∫ g, f (Multiplicative.ofAdd (logPrime p - y), g) ∂ν p

variable [Group G] [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Weighted horizon laws converge vaguely to Lebesgue times Haar probability.
Used for finite-measure inputs on second-countable compact groups. -/
def HorizonLaw (ν : Nat.Primes → Measure G) : Prop :=
  ∀ f : TimeGroup G → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (horizonSum ν f) atTop (𝓝 (∫ z, f z ∂kappa G))

end OAI.NumberTheory.Langlands.ArithmeticIntersections
