module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsBeacons
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Lamp

/-!
# Launch targets simultaneously calibrated in two sectors

Compact charges and the ultra coordinates for reversal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years Wave.WStable
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped InnerProductSpace

variable [Request] [Design] [Scene] [Dial] [Signal] [Rack] [Beacons]

class Balanced : Prop where
  ultra : Ev (∀ a, spool.L 0 (aimMode a) = a.1)
  dual : ∃ c : ℝ, Ev (∀ a t x,
    (⟪Tune.cardLie t x signal, Tune.J (aimMode a)⟫_ℂ).re = d ^ c * (tx t x ⬝ᵥ a.2.ofLp))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
