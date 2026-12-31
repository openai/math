module

public import OAI.NumberTheory.Langlands.AG.GD.FloorAPI
public import OAI.NumberTheory.Langlands.AG.BuildModel
import OAI.NumberTheory.Langlands.AG.GD.FloorTrim
import OAI.NumberTheory.Langlands.AG.Concrete.TinyClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! # Closure: invariant cuts -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

@[scoped instance 100]
theorem floorAPI (k : Type) [Field k] [ChowField k] : GD.FloorAPI k := by
  exact GD.provedFloorAPI k

end OAI.NumberTheory.Langlands.AG.Concrete
