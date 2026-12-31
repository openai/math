module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Input
public import OAI.NumberTheory.Langlands.BlochKato.CentralLaw
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Spectral multiplicities for K and their stationary value
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open FundamentalCurve Wave GlobalLanglandsGroup EulerData

variable [PeriodRings] [LocalWDData]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [MeasurableSpace K] [Wave K] [Stabilizers K] [FullLocal K]

/-- On each compact mode, the wave measure atoms govern the signed spectrum
of the dual Euler function; for central matches, the atom at zero also
measures the geometric central order. -/
def CentralFrequency : Prop :=
  ∀ U : UDual K,
    let A := U.dual.toParam.asRat
    FrequencyBound (freq U) ∧
    A.fullEuler = A.locFamily.euler ∧
    A.fullEuler.AtomSpectrum (freq U) U.poleNum ∧
    ∀ {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal ℚ)},
      X.Geometric → X.HasWeight ι (-1) →
      (A = centralParam K (.id ℚ) ι X ∨ A = (centralParam K (.id ℚ) ι X).dual) →
      (freq U).real {0} = X.ordL ι ∅

variable [Laws K] [Integral K]
    [CharacterLaw K] [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EulerBounds K] [CentralLaw K]

theorem centralFrequency (law : SpectralAnalyticTheorem)
    (bridge : ∀ A : Param (ZF K (.id ℚ)), A.fullEuler = A.locFamily.euler) : CentralFrequency K := by
  intro U A
  have s := atomSpectrum_full law U
  refine ⟨Laws.spectral.bound U, bridge A, s, ?_⟩
  intro p _ ι X g w h
  rw [← s.center, s.tempered.ord_completed (by norm_num), bridge,
    CentralLaw.ord _ g w A h]

end OAI.NumberTheory.Langlands.BlochKato
