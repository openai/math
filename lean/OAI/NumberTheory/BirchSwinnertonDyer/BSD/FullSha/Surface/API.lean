module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Wrap

/-!
# Blackboard output
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Filter

/-- Away from a fixed exceptional set, realization of paired packets
is available for asymptotically large knobs and stages.
See `Surface.BlackboardReady`. -/
theorem Surface.blackboard (X : Surface) :
    ∃ S, ∀ᶠ k in huge, ∀ᶠ s in k.life, X.BlackboardReady S s := by
  exact Blackboard.wrap X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
