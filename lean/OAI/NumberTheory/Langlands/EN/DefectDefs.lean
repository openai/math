module

public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.EN.Shift

/-!
# Defect of a shear

Definitions of Paper 7 wave-measurements `Wv:gates:def-defect`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A : Lab K}

/-- Defect of an arrow: increase of target entropy under the inverse shear. -/
def defect (B : ALab K) (f : Map A B.lab) (x : State G A) (y : State G B.lab) : ℝ :=
  entropy (.snd A B.lab) (push (shear B f).symm (x ⊗ₑ y)) - entropy (.snd A B.lab) (x ⊗ₑ y)

/-- Identity-map defect (D). **Target before source**. -/
def gapD (B : ALab K) (y x : State G B.lab) : ℝ :=
  defect B (.id _) x y

/-- Saturation slack. -/
def slack (x y : State G A) : ℝ :=
  lon y - pairing x y

end OAI.NumberTheory.Langlands.EN
