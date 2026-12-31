module

public import OAI.NumberTheory.Langlands.AG.SpreadProper

import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure
import OAI.NumberTheory.Langlands.AG.SpreadProof

/-! # Closure of spreading out properness -/

namespace OAI.NumberTheory.Langlands.AG

public theorem spreadProper : SpreadProper := by
  exact @proveSpreadProper affineSpreadLaw

end OAI.NumberTheory.Langlands.AG
