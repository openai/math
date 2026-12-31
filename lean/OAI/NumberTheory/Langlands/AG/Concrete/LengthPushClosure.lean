module

public import OAI.NumberTheory.Langlands.AG.LengthPush

import OAI.NumberTheory.Langlands.AG.LengthPushProof
import OAI.NumberTheory.Langlands.AG.LengthClosure
import OAI.NumberTheory.Langlands.AG.PushClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ExactClosure
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.MorphismsRed

/-!
# Cycle-level compatibility with proper push: closure
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete

@[scoped instance 100]
theorem gLengthPush (k : Type) [Field k] : GLengthPushAPI k := by
  exact gLengthPushAPI k (fun _ _ _ h => closedImm_red h)

end OAI.NumberTheory.Langlands.AG.Concrete
