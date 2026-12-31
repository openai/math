module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.PairAcute
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.AcuteAPI

/-! PairAcute supplement to the Acute interface. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  [Stabilizers K] [SecondCountableTopology K] [HasContact K]

def PairAcuteAPI : Prop :=
  ∀ {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (F : Festival A p I), F.Hyp → Criteria.PairAcute A p F.tier F.S F.J

variable {K}

lemma PairAcuteAPI.acute (w : PairAcuteAPI K) : AcuteAPI K :=
  fun F h => (w F h).mono fun _ a => a.mono fun _ b => Bench.PairAcute.acute b h.card

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
