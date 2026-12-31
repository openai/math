module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.TreasuryClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Footlights
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.ArchClosure

/-! Completing the Royal challenge. See also TreasuryClosure (previously here)
for `treasury`, a supply also used for other challenges. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

public theorem royal : Royal True := by
  apply assembly
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ R _
  have pal := (treasury R).palette
  exact ⟨(treasury R).troupe, glint R (Horizontal.archAPI R)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
