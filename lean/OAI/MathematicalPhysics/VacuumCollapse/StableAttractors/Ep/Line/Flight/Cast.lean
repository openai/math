module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.HelmDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthIncidentPullTen

/-!
# Clip a long-flight packet

Outputs from branch state via reconstruction and slot cutoff, and
branch reading from incoming waves.

These definitions are behind `post`, `swell`, `home` in `Post`:
use the equations in `Route` (`post_eq`, etc.). Here as in `Clip`,
a "slot" marks where in time we finish off the wave; the "mail"
is an acceleration profile, from the commutator at the cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false

public section
noncomputable section

open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise

section
variable [Epoch] [Cur]

/-- Uncut incoming beam in aligned comoving representation. -/
@[expose] def recast (b : Birth) (u : CLight) : CLight :=
  pullTenℂ chart u ∘ b.com

/-- Reading branch data (argument `u` is still the Eulerian beam). -/
@[expose] def record (b : Birth) (l : LF) (u : CLight) : State :=
  note b l (recast b u)

namespace Casting

@[expose] section

/-- Combined pre-launch and slot cutoff. -/
def windowFn (b : Birth) (t s : ℝ) : ℝ :=
  Real.smoothTransition (s - (t - 2.5)) * (1 - b.ramp s)

/-- On the branch, the model commutator with the slot ramp.
Using only cp operations and time factors makes this exactly linear
in the profile, and easy to estimate even on parameter arcs. -/
def alarm (b : Birth) (l : LF) (u : CLight) : CLight := fun y =>
  deriv (deriv b.ramp) (y 0) • u y +
    deriv b.ramp (y 0) • ((2 : ℝ) • velo b l u y - cpOpT b (accel1 (glass l).wave 1) u y)

/-- Passage back to Eulerian components (argument still comoving),
with exact spatial cutoff. -/
def castBack (b : Birth) (u : CLight) : CLight := fun y =>
  pullSymℂ (jac chartInv (lab b y)) (b.parcel.seal u y)

end

end Casting

end

open Casting

/-- Mail from a branch profile. -/
@[expose] def blink [Epoch] : ℋ (Birth → LF → State → CLight) :=
  fun b l q => castBack b (alarm b l (rise b l q))

/-- The wave, tapered before the launch and cut off at the slot. -/
@[expose] def sailWave [Epoch] : ℋ (Birth → ℝ → LF → State → CLight) :=
  fun b t l q => castBack b fun y => windowFn b t (y 0) • rise b l q y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
