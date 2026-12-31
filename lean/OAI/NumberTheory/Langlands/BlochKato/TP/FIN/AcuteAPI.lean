module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Acute
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival

/-! Interface for the Acute supplement to `CriteriaAPI`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio

def AcuteAPI (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  [Stabilizers K] [SecondCountableTopology K] [HasContact K] : Prop :=
  ∀ {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (F : Festival A p I), F.Hyp → Criteria.Acute A p F.tier F.S F.J


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
