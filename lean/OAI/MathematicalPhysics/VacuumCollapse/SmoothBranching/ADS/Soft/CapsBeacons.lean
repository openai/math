module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Splice

/-!
# Auxiliary mode targets

Data for the auxiliary perturbations at launch: the desired
oscillator modes for each linear knob.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years Wave.WStable
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

variable [Request] [Design] [Scene] [Dial]

class Beacons where
  aimMode [UIdx] : Launch.Axle →L[ℝ] Tune

export Beacons (aimMode)

class BeaconsOK [Beacons] : Prop where
  price : Ev (‖aimMode‖ ≤ cost ^ 2)
  real : Ev (∀ a, Tune.real (aimMode a))
  low : Ev (∀ a, Tune.cut low (aimMode a) = aimMode a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
