module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgePlay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Split
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams

/-!
# Parameters shared with Part III for detachment in deep sectors

These enter `Shade`, estimates of raw fields evaluated in aligned
coordinates. (Keeping public imports,
even some no longer needed here, to avoid change for clients.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Tip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K H)

variable [Epoch]

/-- H-exponent for depth threshold (leaves room vs
the mild/deep threshold in Fourth/Opt/Mild). -/
def L' : ℝ := Epoch.big 47_080_000

/-- Budget log-H exponent for spatial derivatives on shells. -/
def B : ℝ := Epoch.big 47_000_000

/-- Two-rate cap for deep tails (on a comoving shell). -/
def cap [Cur] : X 4 :=
  X.cons (K.val ^ Region.interior.soft) (fun _ => H.val ^ B)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Tip
