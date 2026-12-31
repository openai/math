module

public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.AsymptoticField.Vector

/-!
# Ambient stability in a workspace

This is stability along *every* trajectory, not just on the material
set which carries the vorticity or on a chosen family of trajectories.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Flow

open Set

variable [Scale]

/-- On the interval `I`, in the workspace of radius `W`, trajectories of
`v` exist, have no radial drift above scale `L`, and have linear
amplification bound `M`. The latter holds both for the velocity itself
and the prescribed field `H` (its Jacobian along the same trajectory).

Nothing is asserted here about higher derivatives or time regularity;
these are supplied separately. -/
structure Room (v H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (I : Set 𝓡) (W L M : ℝ) : Prop where
  exists_traj {a b x} : uIcc a b ⊆ I → ‖x‖ ≤ W →
    ∃ y, CTraj v y (uIcc a b) ∧ y a = x
  norm {a b y} : uIcc a b ⊆ I → CTraj v y (uIcc a b) → ‖y a‖ ≤ W →
    max L ‖y b‖ = max L ‖y a‖
  stable {a b y} : uIcc a b ⊆ I → CTraj v y (uIcc a b) → ‖y a‖ ≤ W →
    LinStable (clin v y) a b M
  program {a b y} : uIcc a b ⊆ I → CTraj v y (uIcc a b) → ‖y a‖ ≤ W →
    LinStable (clin H y) a b M

end Flow

end

end OAI.Analysis.AsymptoticField
