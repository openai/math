module

public import OAI.NumberTheory.Langlands.AG.PerfectAmpleAPI.PerfectDescent
import OAI.NumberTheory.Langlands.AG.PerfectDescentProof
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure

/-! # Closure of ampleness under perfection -/

namespace OAI.NumberTheory.Langlands.AG

public theorem perfectAmpleAPI : PerfectAmpleAPI := by
  have := ampleAPI
  have := affineLimitLaw
  exact provePerfectAmpleAPI

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG.Concrete
public section
attribute [scoped instance] perfectAmpleAPI
end
end OAI.NumberTheory.Langlands.AG.Concrete
