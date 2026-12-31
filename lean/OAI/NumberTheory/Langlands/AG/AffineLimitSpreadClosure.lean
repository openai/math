module

public import OAI.NumberTheory.Langlands.AG.SpreadAPI
import OAI.NumberTheory.Langlands.AG.InvSystem.Noeth
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # The spreading out theorem -/

namespace OAI.NumberTheory.Langlands.AG

public theorem affineSpreadLaw : AffineSpreadLaw := by
  have := affineLimitLaw
  exact InvSystem.spreadLaw

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG.Concrete
public section
attribute [scoped instance] affineSpreadLaw
end
end OAI.NumberTheory.Langlands.AG.Concrete
