module

public import OAI.NumberTheory.Langlands.DG.Lax
import OAI.NumberTheory.Langlands.DG.LaxProof
import OAI.NumberTheory.Langlands.DG.DeepClose

namespace OAI.NumberTheory.Langlands.DG

public theorem lax_closed : LaxLaw := by
  exact @proveLaxLaw strictifyLaw

end OAI.NumberTheory.Langlands.DG
