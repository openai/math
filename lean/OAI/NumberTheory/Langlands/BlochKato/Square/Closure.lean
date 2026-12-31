module

public import OAI.NumberTheory.Langlands.BlochKato.Square.StudioTheory
import OAI.NumberTheory.Langlands.BlochKato.Square.StudioBridge
import OAI.NumberTheory.Langlands.BlochKato.Section.HullClose

/-!
# Square Studio closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

theorem studioTheory : StudioTheory := by
  exact studioBridge hasHulls hasSymLifts hasExtLifts

end OAI.NumberTheory.Langlands.BlochKato.Square
