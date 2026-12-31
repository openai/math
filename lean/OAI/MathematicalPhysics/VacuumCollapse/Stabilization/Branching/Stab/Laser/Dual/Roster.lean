module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Victory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Helmet
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

/-!
# Roster of theaters for the spectral test

Each theater in use is the projection of an active piano trial.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open SmoothBranching.Ultra
open Port.Control.Base (show0)
open Album.Base

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
  [Aperture.Data] [Fill.Rim]
variable {e : Cal.Env}

def hall (p : Hy (Cue e)) (z : Hy ℂ) (pin : Prop) : Theater e where
  ω := pulse
  τ := trial p
  eqn := fun x => ((trial p).scene.lc (trial p).u (x 0) (sp x)).toComplex
  R := (show0 e).ref
  rim := Fill.rim e
  view := Aperture.view e p
  z := z
  venue := venue e + 4
  pin := pin

class Roster [booking : Booking] : Prop where
  book_iff {e : Cal.Env} {N : Theater e} :
    booked N ↔ ∃ (p : Hy (Cue e)) (z : Hy ℂ) (pin : Prop), Active p z pin ∧ N = hall p z pin

export Roster (book_iff)

theorem Active.book [Booking] [Roster]
    {p : Hy (Cue e)} {z : Hy ℂ} {pinned : Prop} (h : Active p z pinned) :
    booked (hall p z pinned) := book_iff.mpr ⟨_, _, _, h, rfl⟩

@[instance_reducible]
def mkBooking : Booking where
  booked {e} N := ∃ (p : Hy (Cue e)) (z : Hy ℂ) (pin : Prop), Active p z pin ∧ N = hall p z pin

theorem mkRoster : Roster (booking := mkBooking) :=
  letI : Booking := mkBooking
  ⟨Iff.rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Dual.mkBooking Stabilization.Branching.Stab.Laser.Dual.mkRoster

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual
