module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric

/-!
# Symmetric chamber charts for paired construction

To realize independent limits in the branching result, we'll require substantial
structure in both the past and future chambers of a single spacetime. To make the
lemmas and arguments applicable in either chamber, we arrange to have the same
coordinates available in each. We implement a change of coordinates on the
Cartesian cylinder X which is homogeneous of degree one, commutes with spatial
rotations, and implements plain time reversal on the time coordinate q (so also
exchanges the axes). It's an involution; it is **not** required to be an isometry.
On applying this map and then entering I shrink-chamber coordinates as usual, we
obtain the second set of chamber coordinates in the future (with the convention of
a shrinking time coordinate, i.e., increasing to the past in the original spacetime).
The transition on the collar of interest is radial inversion about the sphere of
radius 1/8, together with a radial shift of time.

Throughout the construction, when a Bool is used for the side, false means the
past chamber (original Cartesian coordinates), true the future (reflected).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Set Real
open scoped Topology ContDiff

/-- Use the Cartesian frame for side `b`. -/
def turn : Bool → V 4 → V 4
  | false => id
  | true => Mirror.rev

/-- Pull metric into Cartesian frame for side `b`. -/
def face : Bool → Fabric → Fabric
  | false => id
  | true => fun g x => if x = 0 then g x else
      EAlg.ten (Coord.pullback (turn true) (met g) x)

/-- From shrinking chamber coordinates in side `b` into original Cartesian spacetime. -/
def into (b : Bool) (u : V 4) : V 4 := turn b (ofI u)

def outof (b : Bool) (x : V 4) : V 4 := toI (turn b x)

def port (b : Bool) : Set (V 4) := turn b ⁻¹' domI

@[simp] theorem turn_false (x : V 4) : turn false x = x := rfl
@[simp] theorem face_false (g : Fabric) : face false g = g := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
