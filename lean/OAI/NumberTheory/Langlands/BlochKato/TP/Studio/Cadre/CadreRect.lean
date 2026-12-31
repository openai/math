module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp

/-!
# Rectangular slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def Cadre.rect (D : Cadre K) (U : Coef) : Rectangular K D.E where
  t := D.weight U
  A := D.M U
  W := D.X U

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
