module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.Input

/-!
# Spectral energy theorem (statement)

Large proof block interface. See P1 Theorems `modes:energy`, `modes:residual`.
-/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

universe u

/-- Spectral energy theorem. -/
class ModesTheory : Prop where
  spectrum_energy {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G} :
    IsSpectralEnergy E S h →
    IsSpectrum S h ∧ ∀ F : TimeGroup G → ℝ, IsSignal F → 0 ≤ F →
      E F = spectralEnergy (modeMeasure S h) (fun z => (F z : ℂ))

namespace IsSpectralEnergy

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

theorem spectrum [ModesTheory.{u}] (hE : IsSpectralEnergy E S h) : IsSpectrum S h :=
  (ModesTheory.spectrum_energy hE).1

theorem eq_spectralEnergy [ModesTheory.{u}] (hE : IsSpectralEnergy E S h)
    {F : TimeGroup G → ℝ} (hF : IsSignal F) (hF0 : 0 ≤ F) :
    E F = spectralEnergy (modeMeasure S h) (fun z => (F z : ℂ)) :=
  (ModesTheory.spectrum_energy hE).2 F hF hF0

end IsSpectralEnergy

end OAI.NumberTheory.Langlands.ArithmeticIntersections
