module

public import OAI.NumberTheory.Langlands.AG.G.Tau
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-!
# Characterizing tau: closure
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable {k : Type} [Field k] [ChowField k] {X : Space k}

theorem singleTau_iff [QP X] (t : G.all X →ₗ[ℚ] CH X) :
    G.SingleTau t ↔ t = G.rr X := by
  exact G.singleTau_iff t

end OAI.NumberTheory.Langlands.AG.Concrete
