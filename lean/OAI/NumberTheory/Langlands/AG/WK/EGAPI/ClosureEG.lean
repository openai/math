module

public import OAI.NumberTheory.Langlands.AG.EG
import OAI.NumberTheory.Langlands.AG.Complete
import OAI.NumberTheory.Langlands.AG.Net.MeshClosure

public section

namespace OAI.NumberTheory.Langlands.AG

open scoped Concrete

theorem WK.EGAPI.holds (k : Type) [Field k] : WK.EGAPI k := by
  exact WK.Ambient.api WK.Ambient.complete

namespace Concrete
attribute [scoped instance 100] WK.EGAPI.holds
end Concrete

end OAI.NumberTheory.Langlands.AG
