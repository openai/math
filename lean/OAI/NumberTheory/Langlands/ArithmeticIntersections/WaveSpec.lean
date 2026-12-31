module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JumpDefs

/-!
# Wave construction theorem

Statement of a large block of P1 wave:distribution (existence of the wave, uniqueness of
the central distribution, cost). Also includes extensions on jumps to avoid repeating
approximation arguments across the papers.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open TimeGroup

universe u

section

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Wave cost laws on real signals. -/
structure HasWaveCost (E : (TimeGroup G → ℝ) → ℝ≥0∞) (W : LieWave G) : Prop where
  finite {F} : IsGroupTest F → E F ≠ ⊤
  eq {F} : IsGroupTest F → (E F).toReal = poleCost F - W.Lreal (corr F F) / 2
  jump_eq {T : ℝ} {F} : 0 < T → IsGroupTest F → SpanLE F T →
    IntegrableOn (jump F) (window G T) W.Ω ∧
      (E F).toReal = poleCost F + jumpCoeff T * (∫ x, F x ^ 2 ∂kappa G) +
        (∫ z in window G T, jump F z ∂W.Ω) / 4 - W.diff (corr F F) / 2
  disjoint {F H} : IsGroupTest F → IsGroupTest H → Disjoint (tsupport F) (tsupport H) →
    DisjointCost E W.Ω F H
  pureJump : W.PureJump → HasJumpFormula E W.Ω
  pureJump_disjoint : W.PureJump → ∀ {F H}, IsSignal F → IsSignal H → E F ≠ ⊤ → E H ≠ ⊤ →
    (∀ᵐ x ∂kappa G, F x * H x = 0) → DisjointCost E W.Ω F H

/-- Spectral formula for the energy on real signals. -/
def modeEnergy (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (F : TimeGroup G → ℝ) :
    ℝ≥0∞ :=
  spectralEnergy (modeMeasure S h) (fun z => F z)

end

/-- Wave construction theorem (assuming spectrum properties; obtained from the input
via `ModesTheory`). -/
class WaveTheory : Prop where
  dist_ext {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G]
    {L L' : (TimeGroup G → ℂ) → ℂ} : IsCentralDistribution L → IsCentralDistribution L' →
    (∀ (ρ : UDual G) (f : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      L (fun z => f z.1.toAdd * ρ.char z.2) = L' (fun z => f z.1.toAdd * ρ.char z.2)) →
    EqOnTest L L'
  construction {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G} :
    IsSpectrum S h → IsLieWave S h (lieWave S h)
  cost {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G} :
    IsLieWave S h W → HasWaveCost (modeEnergy S h) W

variable {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G] [WaveTheory.{u}]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}

theorem IsSpectrum.isLieWave (hs : IsSpectrum S h) : IsLieWave S h (lieWave S h) :=
  WaveTheory.construction hs

theorem IsLieWave.cost (hw : IsLieWave S h W) : HasWaveCost (modeEnergy S h) W :=
  WaveTheory.cost hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections
