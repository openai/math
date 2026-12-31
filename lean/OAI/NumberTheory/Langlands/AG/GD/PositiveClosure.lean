module

public import OAI.NumberTheory.Langlands.AG.GD.PositiveAmpleAPI.PositiveAPI
import OAI.NumberTheory.Langlands.AG.GD.PositiveProof
import OAI.NumberTheory.Langlands.AG.PerfectDescentClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import OAI.NumberTheory.Langlands.AG.CohomologyClosure
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ExactClosure
import OAI.NumberTheory.Langlands.AG.G.Dev.Lens

/-!
Ampleness from positivity in perfect QP spaces.
-/

public section
namespace OAI.NumberTheory.Langlands.AG

theorem GD.positiveAmpleAPI : GD.PositiveAmpleAPI := by
  exact @GD.PositiveProof.reduce perfectAmpleAPI ampleAPI affineLimitLaw
    (fun _ _ => inferInstance) higher serre G.Dev.lengthAPI Concrete.gBasic

namespace Concrete
attribute [scoped instance] GD.positiveAmpleAPI
end Concrete

end OAI.NumberTheory.Langlands.AG
