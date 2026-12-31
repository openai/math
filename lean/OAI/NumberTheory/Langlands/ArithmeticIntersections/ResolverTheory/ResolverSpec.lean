module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.Input

/-!
# Short interval resolvent block
-/

@[expose] public section
open MeasureTheory TopologicalSpace
open scoped ENNReal ComplexConjugate
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

universe u

/-- Completion of the spectral conclusions by short interval tests. -/
class ResolverTheory : Prop where
  resolve {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G} :
    IsSpectralEnergy E S h →
    (∀ F : TimeGroup G → ℝ, IsSignal F → 0 ≤ F →
      E F = spectralEnergy (modeMeasure S h) (fun z => (F z : ℂ))) →
    ScalarSpectrum S (spectralMeasure S 1 1) →
    (∀ ρ, IsSpectralPair S (poleCoeff ρ) (traceCoeff h ρ)
      (modeMeasure S h ρ) (modeResidual S h ρ)) →
    (∀ ρ σ : UDual G, (∀ g, conj (ρ.char g) = σ.char g) →
      (modeMeasure S h ρ).map (fun x => -x) = modeMeasure S h σ) →
    (∀ B, ShortTest B →
      HasResolvent (fun ρ => shortCoeff (modeMeasure S h ρ) (poleCoeff ρ) B)
        (shortCoeff (spectralMeasure S 1 1) 1 B)) ∧
    (∀ ρ, modeMeasure S h ρ ≠ 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
