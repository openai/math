module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.RTheorem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Lighthouse

/-!
# Lighthouse theorem signature
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Studio

def LighthouseTheorem : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ArtinContact K],
    Pixel.ReceiptAPI K →
    ∀ (S : Stage K), S.Ready →
    ∀ {G : ℕ → Globe} {C : Carillon S.spools (tack K) G} (L : Chimes C),
    L.Reachable S.bed.Wide →
    Lighthouse S L

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
