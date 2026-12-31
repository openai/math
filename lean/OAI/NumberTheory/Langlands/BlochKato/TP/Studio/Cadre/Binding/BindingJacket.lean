module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreRect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.FixedSigned
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Jacket

/-!
# Jackets of the binding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def Cadre.Binding.jacket {D : Cadre K} {P : Packets K}
    (L : D.Binding P) (U : Coef) : Jacket P (D.rect U) where
  S := L.fixed.signed U
  ink := L.ink U

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
