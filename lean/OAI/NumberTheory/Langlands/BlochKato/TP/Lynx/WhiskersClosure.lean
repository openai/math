module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WhiskersAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers.Derive
import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseMain

/-!
# The play criterion for extending to a quoting room
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

public theorem whiskers : WhiskersAPI := by
  apply Whiskers.derive
  exact fun H C a n => ⟨Price.finiteConflict H C a, Price.amalgamation H C n⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
