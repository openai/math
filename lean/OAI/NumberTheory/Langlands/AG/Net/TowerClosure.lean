module

public import OAI.NumberTheory.Langlands.AG.WK.Tower
public import OAI.NumberTheory.Langlands.AG.WK.Continuity
import OAI.NumberTheory.Langlands.AG.Net.Signal
import OAI.NumberTheory.Langlands.AG.Net.Plain
import OAI.NumberTheory.Langlands.AG.Net.MeshClosure

/-!
# Closure for continuity of WK
-/

public section
namespace OAI.NumberTheory.Langlands.AG

theorem Net.towerAPI (k : Type) [CommRing k] : WK.TowerAPI k := by
  have := Net.meshClosure k
  exact Net.tower_aux k

theorem Net.continuityAPI (k : Type) [CommRing k] : WK.ContinuityAPI k := by
  have := Net.towerAPI k
  exact Net.toContinuity

namespace Concrete

attribute [scoped instance] Net.towerAPI Net.continuityAPI

end Concrete

end OAI.NumberTheory.Langlands.AG
