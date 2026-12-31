module

public import OAI.NumberTheory.Langlands.AG.CylinderAPI.Cylinder
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.CylinderProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-! # Closure for the cylinder criterion -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

@[scoped instance] theorem cylinder : CylinderAPI k p := by
  have := chowField k p
  exact cylinderAPI ..

end OAI.NumberTheory.Langlands.AG.Concrete
