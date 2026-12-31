module

public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Choir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.GleamChime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.Vicinal

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Studio

def RTheorem : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ArtinContact K],
    Pixel.ReceiptAPI K →
    ∀ (S : Stage K), S.Ready →
    ∀ {G : ℕ → Globe} {C : Carillon S.spools (tack K) G} (L : Chimes C),
    L.Reachable S.bed.Wide →
    ∀ (p : ℕ) [Fact p.Prime], (L.gleam p).Vicinal

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
