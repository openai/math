module

public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.AG.ChartedLocalDegree
import OAI.NumberTheory.Langlands.AG.AffPos
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure

/-!
# Positivity of local degree
-/

public section
namespace OAI.NumberTheory.Langlands.AG

open scoped Concrete

theorem affPosAPI (k : Type) [Field k] [ChowField k] [IsAlgClosed k]
    [Good (Space.pt k)] : AffPosAPI k := by
  exact affPos k

namespace Concrete

attribute [scoped instance] affPosAPI

end Concrete

end OAI.NumberTheory.Langlands.AG
