module

public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.AG.ChowBuild
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.ECy.Monodromy
import OAI.NumberTheory.Langlands.AG.EulerBuild

/-! # Concrete laws closure: étale cycles -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k] [ChowField k]

theorem condition : ChartCondition k := by
  apply chartCondition
  obtain ⟨c, e, n⟩ := ChartBuild.exists_data k
  exact ⟨c, e.eq, n.1⟩

@[scoped instance 100]
theorem pullFlat : ChartPullFlat k :=
  ⟨(condition k).1⟩

@[scoped instance 100]
theorem normalization : ChartNormalization k :=
  ⟨(condition k).2⟩

@[scoped instance 100]
theorem ecy : ECyAPI k := by
  have := ChartBuild.top k
  exact ECy.api k

@[scoped instance 100]
theorem ecyEuler : ECyEulerAPI k := by
  exact eCyEulerAPI k

end OAI.NumberTheory.Langlands.AG.Concrete
