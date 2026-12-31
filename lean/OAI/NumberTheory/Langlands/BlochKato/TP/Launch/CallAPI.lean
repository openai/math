module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding.Meridian.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed

/-!
# Globe lift principle
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Local

class CallAPI : Prop where
  call {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
    (R : Rates K) [R.Valid] {D : Cadre K} {P : Packets K} {L : D.Binding P}
    {G : ℕ → Globe} :
    L.Fixture R → L.fixed.stage.Primed → ∀ g : D.Gnomon G,
    ∃ (m : L.Meridian g) (C : Carillon L.fixed.stage.spools (tack K) G), m.Chord C

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
