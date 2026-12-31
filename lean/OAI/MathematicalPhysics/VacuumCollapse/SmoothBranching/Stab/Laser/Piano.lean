module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Phi.Stack

/-!
# Linearization at the pre-correction station

This is still an approximate station, with a negligible acceleration source,
but already playing (with alignment). When the detuning outputs are zero,
the uniform estimates needed for seam resolution are available. See Hm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Piano

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open Port.Control.Base (show0)
open Optics.Booth (cmd)
open scoped FastInstances Weyl.Fast

variable [Keys] [Port.Control.Base] [Piano]

def seat (e : Cal.Env) : Hy (Cue e → Take e.θ) :=
  fun p => ((arc e).fn p).take (show0 e).toTake

class PlayAPI [Requested] [Cusp.Engine] : Prop where
  playing {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) :
    Ev ((seat e p).Playing ((arc e).fn p).source)

export PlayAPI (playing)

class ReportAPI [Optics.Booth] [Requested] [Tracks] : Prop where
  priced {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4))
    (ht : Ev ((seat e p).tune (cmd e).rack = 0)) :
    Take.Priced pulse.poly (show0 e).P (seat e p) e.θ.roof

export ReportAPI (priced)

class LockerAPI [Optics.Booth] [Requested] [Cusp.Engine] : Prop where
  stack {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4))
    (ht : Ev ((seat e p).tune (cmd e).rack = 0)) :
    ∃ r : Hy Props, Phi.Stack pulse.poly (Ultra.Box.unit ∅) r (seat e p)

export LockerAPI (stack)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Piano
