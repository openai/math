module

public import OAI.NumberTheory.Langlands.AG.BranchGeometry
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.ClosureRange
import OAI.NumberTheory.Langlands.AG.Branch.GeometryProof

/-!
# Geometry closure
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k] [IsAlgClosed k]

@[scoped instance 100]
theorem branchGeometryAPI : BranchGeometryAPI k := by
  have := chartedAPI k
  have := rangeAPI k
  exact Branch.geometryAPI k

end OAI.NumberTheory.Langlands.AG.Concrete
