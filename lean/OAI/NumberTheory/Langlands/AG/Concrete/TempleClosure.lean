module

public import OAI.NumberTheory.Langlands.AG.GD.Temple
import OAI.NumberTheory.Langlands.AG.GD.TempleProof
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.GD.PositiveClosure

/-!
# Temple API closure
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Concrete

open Set _root_.CategoryTheory AG Space

scoped instance (k : Type) [Field k] : GD.TempleAPI k := by
  have := chartedAPI k
  exact GD.templeAPI

end OAI.NumberTheory.Langlands.AG.Concrete
