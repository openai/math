module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Sky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MixedCentral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModePacking
import OAI.NumberTheory.Langlands.UnitDecay

/-!
# Obtaining the sky from packing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open OAI.MeasureTheory

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}


omit [T2Space G] in
theorem IsSpectralEnergy.centralize (he : IsSpectralEnergy E S h) :
    IsSpectralEnergy E S (fun p => Langlands.centralize (h p)) := by
  have := he.prob
  exact { he with
    mixed := he.mixed.centralize he.mul_right
    prob := fun _ => inferInstance }

theorem IsSpectralEnergy.sky [SignedTheory] (he : IsSpectralEnergy E S h) :
    Nonempty (SpecSky E S h) := by
  have := he.prob
  have hs := he.scalarPacked 1 one_pos
  obtain ⟨M,hM⟩ := SignedTheory.scalar he.sparse (.inr ⟨1,one_pos,hs⟩)
  have hsigned (X : UDual G) : ∃ μ ν,
      IsSignedSpectrum S (poleCoeff X) (traceCoeff h X) μ ν ∧ NullSingletonClass ν := by
    have hp := he.centralize.mixedPacked (fun p _ => isCentralMeasure_centralize _) X 1 one_pos
    rw [traceCoeff_centralize] at hp
    obtain ⟨μ,C,-,rep,hg⟩ := SignedTheory.signed he.sparse
      (fun m _ => norm_traceCoeff_le X h m) one_pos hs hp
    have := hg.hasTemperateGrowth
    refine ⟨_,_,rep.signed ?_, ⟨fun t => weightMeasure_absolutelyContinuous _ _ ?_⟩⟩
    · exact (IsPolyDensity.const C).mul ((IsPolyDensity.const 1).add (IsPolyDensity.id.pow 2))
    · simp
  choose light dark signed diffuse using hsigned
  exact ⟨⟨he,hM.canonical he.sparse,light,dark,signed,diffuse⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
