module

public import OAI.NumberTheory.Langlands.AG.GAPI

import OAI.NumberTheory.Langlands.AG.Exact

/-!
# Closure of basic G theory
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete


@[scoped instance 100]
theorem gBasic (k : Type) [Field k] : GBasic k := by
  exact AG.gBasic k

end OAI.NumberTheory.Langlands.AG.Concrete
