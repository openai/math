module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Energy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Step profiles with tiny energy

The tiny-function approximation, here allowing a lower obstacle on any
compact set, arbitrarily close to the limiting unit-mass-and-moment function.
The energy is the extended-nonnegative spectral energy of the signal.
-/

public section

open Multiplicative

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

class EmberTheory : Prop where
  unit : ∃ ξ : ℝ → ℝ, Continuous ξ ∧ (∀ x, 0 < ξ x) ∧
    (∫ x, ξ x) = 1 ∧ (∫ x, Real.exp x * ξ x) = 1 ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      IsSpectrum (ramPrimes K) (frobLaw K) →
      ∀ s : Set ℝ, IsCompact s → ∀ ε : ℝ, 0 < ε →
        ∃ f : Profile Gal(K/ℚ), f.Step ∧ f.mass = 1 ∧ f.moment ≤ 1 + ε ∧
          (∀ x ∈ s, ∀ g, ξ x - ε ≤ f (ofAdd x, g)) ∧
          energy K f.signal ≤ ENNReal.ofReal ε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
