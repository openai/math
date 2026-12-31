module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.ManifestAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.LookIn
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio

theorem manifestAPI [Fabric.ForestTheorem]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
    (fr : Fabric.FrostTheorem) (rc : Pixel.ReceiptAPI K) : ManifestAPI K := by
  refine lookIn ?_ fr rc
  intro K _ _ _ _ _ p _ E N T h R w ne t
  exact Quad.cart h (Quad.cross_frozen R ne t)

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
