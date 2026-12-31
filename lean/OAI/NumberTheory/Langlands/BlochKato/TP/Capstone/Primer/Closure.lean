module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.API
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Assembly
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-! Supply the Primer guarantees. -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer

theorem api : API := by
  exact @assemble edgeGeometryDone sprayDone FinPlace.resCard_comp

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer
