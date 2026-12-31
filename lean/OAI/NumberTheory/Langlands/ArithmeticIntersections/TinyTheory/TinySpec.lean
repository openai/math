module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Tiny energy by truncating theta

A consequence of P1 scalar:xi for P8. No Lie hypothesis needed.
-/

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

universe u

/-- Smooth positive scalar profile, majorizing any given fixed window, with energy
exponentially small (any exponent) as a function of the time cutoff. -/
class TinyTheory : Prop where
  tiny {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G} (hs : IsSpectrum S h) (R : ℝ) :
    ∃ C : ℝ, ∀ a : ℝ, ∀ᶠ T : ℝ in atTop,
      ∃ (f : Profile G) (v : ℝ → ℝ),
        ContDiff ℝ ∞ v ∧ (∀ z, f z = v z.1.toAdd) ∧
        (∀ z, f z ≤ C) ∧ f.mass + f.moment ≤ C ∧
        (∀ z ∈ window G R, 1 ≤ f z) ∧ Function.support f ⊆ window G T ∧
        modeEnergy S h f.signal ≤ ENNReal.ofReal (Real.exp (-a*T))
  sequence {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G} (hs : IsSpectrum S h) (R : ℝ) :
    ∃ (C : ℝ) (f : ℕ → Profile G) (v : ℕ → ℝ → ℝ),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ (∀ z, f n z = v n z.1.toAdd) ∧
        (f n).mass + (f n).moment ≤ C ∧
        (∀ z ∈ window G R, 1 ≤ f n z ∧ f n z = f 0 z)) ∧
      Tendsto (fun n => modeEnergy S h (f n).signal) atTop (nhds 0)
  /-- Unit mass and exponential moment; local uniform convergence. -/
  unit : ∃ ξ : ℝ → ℝ,
    Continuous ξ ∧ (∀ x, 0 < ξ x) ∧ (∫ x, ξ x) = 1 ∧ (∫ x, Real.exp x * ξ x) = 1 ∧
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      {S : Set Nat.Primes} {h : Nat.Primes → Measure G}, IsSpectrum S h →
    ∃ v : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ (∀ x, 0 ≤ v n x) ∧
        (∫ x, v n x) = 1 ∧ (∫ x, Real.exp x * v n x) = 1) ∧
      TendstoLocallyUniformly v ξ atTop ∧
      Tendsto (fun n => modeEnergy S h (fun z =>
        Real.exp (z.1.toAdd / 2) * v n z.1.toAdd)) atTop (nhds 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
