module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Hue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch

/-!
# Cadre pigment axioms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Cadre.Pigment

variable {D : Cadre K}

/-- The rectangular pulse gauge estimates hold, for all coefficient orders with
a uniform absolute constant. -/
def Sane (p : D.Pigment) (C : ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m], Swatch D.E D.b (D.X (Coef.pair m)) m C (p.low m)

def OK (p : D.Pigment) : Prop := ∃ C, p.Sane C

end Cadre.Pigment

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
