module

public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.AG.Cup.Detailed
import OAI.NumberTheory.Langlands.AG.Cup.Recipe
import OAI.NumberTheory.Langlands.AG.Concrete.CupBaseClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.AG.Cup.Split

/-!
# Intersection theory closure
-/

public section
namespace OAI.NumberTheory.Langlands.AG

open scoped Concrete

attribute [local instance] Cup.split_ready

theorem Cup.intersectionAPI (k : Type) [Field k] [ChowField k] : Cup.API k := by
  exact (Cup.construction k).1

theorem Cup.detailedAPI (k : Type) [Field k] [ChowField k] : Cup.Detailed k := by
  exact (Cup.construction k).2

namespace Concrete

attribute [scoped instance] Cup.intersectionAPI Cup.detailedAPI

end Concrete

end OAI.NumberTheory.Langlands.AG
