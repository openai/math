module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs

/-!
# Values of the wave on character tests

P1 wave:formula for irreducibles.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Real

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Spectral side of the wave formula on `f(x) χρ(g)`. -/
def modeWave (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (ρ : UDual G) (f : ℝ → ℂ) : ℂ :=
  poleCoeff ρ * pole f -
    (ρ.dim : ℂ) / (2 * π) * ∫ t, angFT f t ∂modeMeasure S h ρ

end OAI.NumberTheory.Langlands.ArithmeticIntersections
