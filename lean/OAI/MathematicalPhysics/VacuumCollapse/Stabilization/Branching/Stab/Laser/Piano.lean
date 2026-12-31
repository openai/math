module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Stack
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Piano

open scoped Names

open_stabilization_methods

/-!
# Linearization at the pre-correction station

This is still an approximate station, with a negligible acceleration source,
but already playing (with alignment). When the detuning outputs are zero,
the uniform estimates needed for seam resolution are available. See Hm.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra
open Port.Control.Base (show0)
open Optics.Booth (cmd)
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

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

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Piano
