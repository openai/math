module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Outputs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Base
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Output rows

Assign exactly one path coordinate per output row of the modulation
problem (Hl2; Hn1). This is in addition to the power block.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Keys
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Optics.Booth (cmd)
open Port.Control.Base (show0)

abbrev dn [Optics.Booth] (e : Cal.Env) : Finset Code.Node :=
  (cmd e).job.c.nodes

abbrev onodes [Port.Control.Base] (e : Cal.Env) : Finset (ℤ × ℕ) :=
  (show0 e).east.cells (show0 e).P

abbrev bn [Optics.Booth] (e : Cal.Env) : Finset Meter :=
  board (cmd e).job ∅ (cmd e).device.rows

class Index [Port.Control.Base] [Optics.Booth] [Keys] where
  dkey (e : Cal.Env) : Fin (d e) ≃ dn e
  okey (e : Cal.Env) : Fin (o e) ≃ onodes e
  bkey (e : Cal.Env) : Fin (b e) ≃ bn e

export Index (dkey okey bkey)

@[instance_reducible]
def makeKeys [Port.Control.Base] [Optics.Booth] : Keys where
  d e := Fintype.card (dn e)
  o e := Fintype.card (onodes e)
  b e := Fintype.card (bn e)

@[instance_reducible]
def makeIndex [s : Port.Control.Base] [c : Optics.Booth] :
    @Index s c makeKeys :=
  letI : Keys := makeKeys
  ⟨fun e => (Fintype.equivFin (dn e)).symm,
    fun e => (Fintype.equivFin (onodes e)).symm,
    fun e => (Fintype.equivFin (bn e)).symm⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Keys.makeKeys Stabilization.Branching.Stab.Laser.Keys.makeIndex

end Keys
end

namespace Album
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Optics.Booth (cmd)
open Port.Control.Base (show0)
open Base

variable [Port.Control.Base] [Optics.Booth]

def meter (e : Cal.Env) (a : Album e.θ) : Meter → ℝ :=
  (show0 e).doutputs (cmd e) a.band.u a.v a.xi a.knobs

variable [Keys] [Keys.Index] [Base]

/-- The real columns realize the coordinate inputs; outside the active job
knobs they have zero knob derivative. The echo column for each allocator
row achieves that single output there. -/
structure Track (e : Cal.Env) : Prop where
  knobs : (zero e).knobs = (cmd e).knobs
  inactive (p : Cue e) (k) (hk : k ∉ (cmd e).adjust) :
    (beam e p).knobs k = 0
  d (p : Cue e) (i) :
    (show0 e).dtune (cmd e).rack (beam e p).band.u (Keys.dkey e i) = p.2.1 i
  o (p : Cue e) (i) :
    meter e (beam e p) (.alloc (Keys.okey e i)) = p.2.2.1 i
  b (p : Cue e) (i) :
    meter e (beam e p) (Keys.bkey e i) = p.2.2.2 i
  alloc (z : ℂ) (hz : ‖z‖ = 1) (i j : OKey e) (w : ℂ) :
    meter e (echo e z i w) (.alloc (Keys.okey e j)) = if j = i then w.re else 0

class Disc [Requested] : Prop where
  track {e : Cal.Env} (he : Requested.valid e) : Track e

export Disc (track)

end Album

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
