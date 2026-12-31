module

public import OAI.NumberTheory.Langlands.AG.Branch.Grounded.Ground
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.Branch.GroundProof
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureGeometry
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent

/-! Ordinary branch model. -/

namespace OAI.NumberTheory.Langlands.AG.Concrete

public theorem grounded (p : ℕ) (k : Type) [Field k] [IsAlgClosed k]
    [Fact p.Prime] [CharP k p] [PerfectRing k p] : Branch.Grounded p k := by
  have := classifierExists k
  exact Branch.grounded p k

end OAI.NumberTheory.Langlands.AG.Concrete
