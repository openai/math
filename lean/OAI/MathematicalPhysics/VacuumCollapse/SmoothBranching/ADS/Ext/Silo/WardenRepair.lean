module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Quiet reference across the annulus

To use for nomination (and to assess the wake), incorporate the
quiet metric, resetting over part of the annular pitch collar.
The allowance `quiet` accommodates some margin beyond the transition.

Here are paired definitions at real and zoom scalars. Only spine data
is actually used from the annulus.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open T.Glide

/-- Mask argument, as a function of relative signed distance. Gives
one (after smooth transition) within half-width, zero beyond .8. -/
def repairArg {R : Type} [Field R] (t : R) : R :=
  2 - 4 * t ^ 2

def repair (a : Ann ℝ) (venue : Cloth ℝ) : Cloth ℝ :=
  fun x =>
    let w := Real.smoothTransition (repairArg ((a.pitch x - a.p₀) / a.quiet))
    venue x + w • (a.gCart x - venue x)

def repairK [Zoom] (a : Ann K) (venue : Cloth K) : Cloth K :=
  fun x =>
    let w := K.smoothTransition (repairArg ((a.pitch x - a.p₀) / a.quiet))
    venue x + w • (a.gCart x - venue x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
