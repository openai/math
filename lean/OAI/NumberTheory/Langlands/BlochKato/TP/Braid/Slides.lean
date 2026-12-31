module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Braid
public import OAI.NumberTheory.Langlands.BlochKato.TP.GoalieDeck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Braid

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (Z : Zoom D.E) (I : Batch)

abbrev Slides := ((B.oil.deck I).ball Z).canopy.X

abbrev drum : Window ((B.oil.deck I).ball Z) (B.Slides Z I) :=
  ((B.oil.deck I).ball Z).canopy.window

end OAI.NumberTheory.Langlands.BlochKato.TP.Braid
