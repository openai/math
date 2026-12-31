module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PurePoint

/-!
# The sky: preliminary positive-negative data for the spectrum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory _root_.OAI.NumberTheory.Langlands.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}


/-- Preliminary spectral data obtained from packing. -/
structure SpecSky (E : (TimeGroup G → ℝ) → ℝ≥0∞)
    (S : Set Nat.Primes) (h : Nat.Primes → Measure G) where
  input : IsSpectralEnergy E S h
  scalar : ScalarSpectrum S (spectralMeasure S 1 1)
  light : UDual G → Measure ℝ
  dark : UDual G → Measure ℝ
  signed (X) : IsSignedSpectrum S (poleCoeff X) (traceCoeff h X) (light X) (dark X)
  diffuse (X) : NullSingletonClass (dark X)

namespace SpecSky

open Analysis.Langlands

variable (s : SpecSky E S h)

instance light_temperate (X) : (s.light X).HasTemperateGrowth := (s.signed X).pos
instance dark_temperate (X) : (s.dark X).HasTemperateGrowth := (s.signed X).neg
instance dark_null (X) : NullSingletonClass (s.dark X) := s.diffuse X

/-- The candidate atomic measure, before we verify its properties. -/
def M (X) := purePoint (s.light X)

instance light_locallyFinite (X) : IsLocallyFiniteMeasure (s.light X) :=
  Measure.isLocallyFiniteMeasure_of_hasTemperateGrowth _

lemma pure (X) : PurePoint (s.M X) := purePoint_pure _

lemma M_singleton (X) (t) : s.M X {t} = s.light X {t} := purePoint_singleton ..

instance temperate (X) : (s.M X).HasTemperateGrowth :=
  Measure.HasTemperateGrowth.mono (purePoint_le (s.light X)) inferInstance

instance locallyFinite (X) : IsLocallyFiniteMeasure (s.M X) :=
  Measure.isLocallyFiniteMeasure_of_hasTemperateGrowth _

/-- Energy step. -/
def Exact : Prop := ∀ F, IsSignal F → 0 ≤ F →
  E F = spectralEnergy s.M (fun z => (F z : ℂ))

/-- Atom step. -/
structure Heavy : Prop where
  mass (ρ t) : 0 < s.M ρ {t} →
    2 * Real.pi ≤ ρ.dim * (s.M ρ).real {t}
  mass_zero (ρ) : HasRealType ρ → 0 < s.M ρ {0} →
    4 * Real.pi ≤ ρ.dim * (s.M ρ).real {0}

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
