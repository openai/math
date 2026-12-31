module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.PairAcuteAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.PitchAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.HotInj

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio

theorem pairAcuteAPI [Fabric.ForestTheorem]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
    (fr : Fabric.FrostTheorem) (rc : Pixel.ReceiptAPI K) : PairAcuteAPI K := by
  refine pitchPairAPI fr rc ?_
  intro E p _ ι u s κ P k hk hs X Y hx hy
  exact Tower.hotInj P hk hs hx hy

theorem acuteAPI [Fabric.ForestTheorem]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
    (fr : Fabric.FrostTheorem) (rc : Pixel.ReceiptAPI K) : AcuteAPI K := by
  exact PairAcuteAPI.acute (pairAcuteAPI fr rc)

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
