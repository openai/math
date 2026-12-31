module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed

/-!
# Signed slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def Fixed.signed (D : Fixed K) (U : Coef) : Signed D.P D.E where
  t := D.weight U
  A := D.M U
  W := D.X U

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
