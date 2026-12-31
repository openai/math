module

public import OAI.NumberTheory.Langlands.AG.SerreAPI
public import OAI.NumberTheory.Langlands.AG.PBPushAPI.PBAPI

import OAI.NumberTheory.Langlands.AG.Serre
import OAI.NumberTheory.Langlands.AG.PB
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ExtensionClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-!
# Closure for projective coherence and projective bundle push
-/

public section
namespace OAI.NumberTheory.Langlands.AG

theorem pbPush : PBPushAPI := by
  exact @pbPushAPI Grass.api extensionAPI higher

theorem serre : SerreAPI := by
  exact @serreAPI higher Grass.api extensionAPI ampleAPI embeddingAPI

namespace Concrete

attribute [scoped instance] pbPush serre

end Concrete
end OAI.NumberTheory.Langlands.AG
