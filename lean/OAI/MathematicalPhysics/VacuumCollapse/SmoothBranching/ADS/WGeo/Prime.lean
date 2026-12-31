module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Pose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stem

/-!
# The primary equilibrium

Data interface, ADS §H: the compensated primary. The common angular
field (mean zero) is its W. We specify here also the linear slice for
eventual steering and station corrections (used for axially equivariant
corrections in row tubes). This one slice works throughout the perturbation
procedure, including very high precision steering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave
open Pose (clr major minor)

variable [Request] [Design] [Book] [Block] [Loom]

/-- Only carrier waves. -/
def Pose.CarrierOnly (x : Sheaf) : Prop :=
  ∀ w, x w ≠ 0 → ∃ e : Side, w = Mem.Stem.car (clr e)

/-- The primary ideal solution. -/
class Prime where
  pose : Pose
  stem : Mem.Stem

namespace Prime

/-- Pack the correction pair as a tangent. -/
def delta (x : Sheaf) (u : Word) : Bud :=
  { (0 : Bud) with X := x, nu := u }

variable [Prime]

/-- Slice: phase conditions, fixed chamber energies,
fixed dilation and tilt pins, fixed time pin on first chamber only. -/
structure slice (x : Sheaf) (u : Word) : Prop where
  phase : stem.phaseTest x = 0
  ears (i : Chamber) :
    stem.dEars (delta x u) (clr (major i)) +
    stem.dEars (delta x u) (clr (minor i)) = 0
  time : stem.dPins (delta x u) 1 0 = 0
  space (i k) : k ≠ 0 → stem.dPins (delta x u) i k = 0
  inactive (i) : ¬ stem.Active i → u i = 0

end Prime

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
