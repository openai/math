module

public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.AG.Cup.Base

import OAI.NumberTheory.Langlands.AG.Cup.Degree.BaseBuild
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-!
# Cup base theorem activation
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace Concrete

open ChowBuild

@[scoped instance 100]
theorem degreeBaseAPI (k : Type) [Field k] [ChowField k] : Cup.DegreeBaseAPI k := by
  let := ZeroCast.charP k (ringChar k)
  have := ampleAPI
  exact Cup.Degree.api k (ringChar k)

end Concrete
end OAI.NumberTheory.Langlands.AG
