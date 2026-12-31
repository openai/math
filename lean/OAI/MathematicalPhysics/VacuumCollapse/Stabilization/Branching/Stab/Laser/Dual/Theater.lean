module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.CoreBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Mold
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

/-!
# Theater of the dual argument

A projection of the campaign data used in the spectral proof of Hm3.
We need the geometry at the standard reference as well as the actual equation
(on a take with the laser switched on and an approximation error allowed).
The interactions between the high-frequency and red-source pieces of the
spectral proof can refer just to this common projection. We record availability
of a campaign through a predicate on this data.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open SmoothBranching.Ultra SmoothBranching.WJ SmoothBranching.Wedge SmoothBranching.EAlg

structure Theater (e : Cal.Env) where
  ω : Scale
  /-- Actual take. -/
  τ : Hy (Take e.θ)
  /-- Complexified wave coefficients (no feedback). -/
  eqn : Hy (Eqn SymIx)
  /-- Reference geometry. -/
  R : Ref e.θ.a
  /-- The mold used to cap the wedge. -/
  rim : Mold
  /-- Actual wedge view, using slot coordinates near the red ray. -/
  view : Hy View
  /-- Twist. -/
  z : Hy ℂ
  /-- Venue for control pages. -/
  venue : ℝ
  /-- Test without controls? -/
  pin : Prop

class Booking where
  booked {e : Cal.Env} : Theater e → Prop

export Booking (booked)

namespace Theater

variable {e : Cal.Env} (N : Theater e)

abbrev P := N.R.P

def slot : Hy (ℝ → Frame.Slot e.θ.a) :=
  fun t => (N.τ.slots t).frame

def Z : Hy (V 4 → V 4) := Frame.unchart N.slot

def wedge : Hy (Set (V 4)) := N.rim.D N.view (-1) 0

def region : Set (V 4) := N.rim.D N.R.view (-1) 0

def cap := N.rim.cap (-1)

def src (t : ℝ) := (N.R.s t).pt t

def outside : Set (V 4) := {x | 0 < N.R.h.gap x}

def caus : V 4 → V 4 → Prop :=
  (Lor.ofSlice N.R.g).Causal (Geometry.shell 0 0.133)

/-- Traveling-price protocol in this theater. Here we ask for quiet everywhere
in the testing region, not just at clean points. -/
def pitch : Pitch SymIx where
  scale := N.ω
  e := N.eqn
  m := e.θ.S + 1050
  z := N.z
  T := N.P
  region := N.region
  clear := N.region
  outside := N.outside
  src := N.src
  caus := N.caus
  D := N.wedge
  Z := N.Z
  r := e.θ.S / 10

end Theater

/-- Prices obeying the protocol must be negligible on high tests. -/
class TravelAPI [Booking] : Prop where
  safe {e : Cal.Env} {N : Theater e} (h : booked N) : SafePitch N.pitch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual
