module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Brittle
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Balance
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Dawn

/-!
Compact Euler relation (P9), closure.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

theorem cellAPI [SysAPI] : CellAPI := by
  exact balanced Run.twilight

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
