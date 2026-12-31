module

public import OAI.NumberTheory.Langlands.WaveHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RepZDefs

/-!
# Wave distribution conclusions

Package for Paper 1 wave:distribution & wave:marginal.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsCompactLie G] [BorelSpace G]

/-- Spectral formula for one representation and spectral weight. -/
def WaveFormula (L : (TimeGroup G → ℂ) → ℂ) (X : URep G) (ν : Measure ℝ) : Prop :=
  ∀ (f : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    Integrable (angFT f) ν ∧
    L (fun z => f z.1.toAdd * X.char z.2) =
      (1 : FRep ℂ G).homDim X.rep * pole f - ∫ t, angFT f t ∂ν

/-- Wave distribution package, including uniqueness and determination by smooth heights.
`IsWaveForm` includes the representation of a positive semidefinite form by sum of squares. -/
structure WaveDistribution (S : Set Nat.Primes) (h : Nat.Primes → Measure G) : Prop where
  isLieWave : IsLieWave S h (lieWave S h)
  formula (X) : WaveFormula (lieWave S h).L X (repZ S h X)
  mode (ρ : UDual G) : repZ S h ρ.urep = modeZ S h ρ
  specMass (X) (t) : t ∈ (repZ S h X).support →
    1 ≤ (repZ S h X).real {t}
  specNonzero (X : URep G) : X.dim ≠ 0 → repZ S h X ≠ 0
  cost : HasWaveCost (modeEnergy S h) (lieWave S h)
  height {H} : HasAffineHeight H (modeEnergy S h) → HasWaveHeight H (lieWave S h)
  unique {L} : IsCentralDistribution L →
    (∀ X, WaveFormula L X (repZ S h X)) →
    EqOnTest L (lieWave S h).L
  uniqueForm {W} : IsWaveForm W → EqOnTest W.L (lieWave S h).L →
    W.Ω = (lieWave S h).Ω ∧ W.A = (lieWave S h).A
  viaHeight {W H} : IsWaveForm W → HasWaveHeight H W →
    HasWaveHeight H (lieWave S h) →
    EqOnTest W.L (lieWave S h).L
  uniqueWeight {X ν} : WaveFormula (lieWave S h).L X ν → ν = repZ S h X

universe u

/-- Wave distribution theorem statement (spec class). -/
class WavePackage : Prop where
  out {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [IsCompactLie G] [BorelSpace G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G} :
    IsSpectrum S h → WaveDistribution S h

end OAI.NumberTheory.Langlands.ArithmeticIntersections
