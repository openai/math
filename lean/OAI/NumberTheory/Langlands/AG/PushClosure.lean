module

public import OAI.NumberTheory.Langlands.AG.Projection
public import OAI.NumberTheory.Langlands.AG.SerreAPI
import OAI.NumberTheory.Langlands.AG.Projection.Result
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.CohomologyClosure
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChowClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ExactClosure
import OAI.NumberTheory.Langlands.AG.LengthClosure

/-!
# Closure for proper coherence and proper push on G

Also the relative activation of CapProjAPI over CapAPI; for absolute
one see ProjectionClosure.
-/

namespace OAI.NumberTheory.Langlands.AG

attribute [local instance] higher serre ampleAPI chowLemma Concrete.gBasic gLengthExact

local instance (k : Type) [Field k] : Devissage.RedClosedAPI k :=
  ⟨fun h => closedImm_red h⟩

public theorem properAPI : ProperAPI := by
  exact ⟨fun hf hm => Devissage.proper_coherence hf hm⟩

public theorem gPushAPI (k : Type) [Field k] : GPushAPI k := by
  exact PushProof.api

public theorem capProjRel (k : Type) [Field k] [CapAPI k] : CapProjAPI k := by
  have := gPushAPI k
  exact Projection.api

namespace Concrete

attribute [scoped instance] properAPI gPushAPI

end Concrete

end OAI.NumberTheory.Langlands.AG
