module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Recover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Basic

/-!
# Compact: Recovering a connected matrix group from a profile law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

theorem open_component (U : Subgroup (G n)) [CompactSpace U] (hu : IsU U) :
    IsOpen (connectedComponent (1 : U)) := by
  exact Lie.component_open (isU_iff.mp hu)

/-- The joint law of spectra and all characters detects the abstract compact
connected subgroup of the unitary group; with scalar commutant, can match the
trace as well. The characters can be paired arbitrarily before testing for
equality of laws (only surjectivity required). -/
theorem recover
    (K L : Subgroup (G n))
    [CompactSpace K] [CompactSpace L]
    [ConnectedSpace K] [ConnectedSpace L]
    (hK : IsU K) (hL : IsU L)
    {ι : Type*} (x : ι → K →ₜ* ℂ) (y : ι → L →ₜ* ℂ)
    (fullx : Function.Surjective x) (fully : Function.Surjective y)
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure K) (ν : Measure L)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulLeftInvariant ν]
    (law : ∀ F : ((ℂ → ℂ) × (ι → ℂ)) → ℂ, Continuous F →
      ∫ k, F (profile x k) ∂μ = ∫ l, F (profile y l) ∂ν) :
    ∃ e : K ≃ₜ* L, ScalarOnly K → ScalarOnly L → ∀ k : K,
      Matrix.trace ((e k).val : M n) = Matrix.trace (k.val : M n) := by
  exact Same.recover hK hL fullx fully (same_of_integrals μ ν law)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact
