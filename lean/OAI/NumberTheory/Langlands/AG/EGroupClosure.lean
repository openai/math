module

public import OAI.NumberTheory.Langlands.AG.CapBundle
import OAI.NumberTheory.Langlands.AG.EG.PlainCase
import OAI.NumberTheory.Langlands.AG.Net.MeshClosure

public section

namespace OAI.NumberTheory.Langlands.AG

open scoped Concrete

theorem CapAPI.holds (k : Type) [Field k] : CapAPI k := by
  exact EG.Plain.api EG.plain

theorem CapResolveAPI.holds (k : Type) [Field k] : CapResolveAPI k := by
  exact EG.Plain.resolve_api EG.plain

theorem CapBundleAPI.holds (k : Type) [Field k] : CapBundleAPI k := by
  exact EG.bundle_api

namespace Concrete
attribute [scoped instance 100] CapAPI.holds CapResolveAPI.holds CapBundleAPI.holds
end Concrete

end OAI.NumberTheory.Langlands.AG
