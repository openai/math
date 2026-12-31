module

public import OAI.NumberTheory.Langlands.AG.GoodBounds
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.GoodBoundsProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ConstructibleClosure
import OAI.NumberTheory.Langlands.AG.SceneClosure

/-! # Fiber bound closure -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

include p

theorem ratBound : RatBoundAPI k := by
  have := chowField k p
  have := fiberDimAPI
  have := sceneAPI k
  exact ratBoundAPI p

end OAI.NumberTheory.Langlands.AG.Concrete
