module

public import OAI.NumberTheory.Langlands.AG.RegSmoothAPI.RegSmooth

import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.ChowBuild.Reg

/-!
# Regular coherent smooth perfection activation
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete


@[scoped instance 100]
theorem regSmoothAPI (k : Type) [Field k] : RegSmoothAPI k := by
  exact ChowBuild.regSmoothAPI k

end OAI.NumberTheory.Langlands.AG.Concrete
