module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.ArtinContact

/-!
# A1 interface: law on a ready Stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio



class A1Law : Prop where
  strong : ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [Stabilizers K] [HasContact K] [ArtinContact K],
    Pixel.ReceiptAPI K → ∀ {S : Stage K}, S.Ready → Strong S
