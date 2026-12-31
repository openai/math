module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.FixedStage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-!
# Relating the actions through Lens
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding.Meridian

open Local

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {D : Cadre K} {P : Packets K} {L : D.Binding P}
  {G : ℕ → Globe} {g : D.Gnomon G}

def Chord (m : L.Meridian g) (C : Carillon L.fixed.stage.spools (tack K) G) : Prop :=
  ∀ i U s, (C.act i U).run s = m.ray i U s

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding.Meridian
