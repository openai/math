module

public import OAI.NumberTheory.Langlands.AG.Net
import OAI.NumberTheory.Langlands.AG.Net.MeshProof
import OAI.NumberTheory.Langlands.AG.MeshSupport

/-!
# Closure for the mesh API
-/

public section
namespace OAI.NumberTheory.Langlands.AG

open Mesh

theorem Net.meshClosure (k : Type) [CommRing k] : MeshAPI k := by
  have := Net.meshFlatAPI k
  exact Net.meshAPI k (fun h P s => P.mesh_support h s)

namespace Concrete

attribute [scoped instance] Net.meshClosure

end Concrete

end OAI.NumberTheory.Langlands.AG
