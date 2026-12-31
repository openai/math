module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.AG.Accept.API
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.VouchClosure
import OAI.NumberTheory.Langlands.AG.ExpFrame
import OAI.NumberTheory.Langlands.AG.TangentFrob
import OAI.NumberTheory.Langlands.AG.Gem

/-! # Acceptance via RR-lite (through bundle resolution).
-/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

@[scoped instance 100]
theorem acceptAPI (k : Type) [Field k] [ChowField k] : Accept.API k := by
  have : Fact (ringChar k).Prime := ChowField.prime
  exact Accept.gem (Tangent.frobeniusDynamics k (ringChar k)) (fun X _ _ => rr_line_exp X)

end OAI.NumberTheory.Langlands.AG.Concrete
