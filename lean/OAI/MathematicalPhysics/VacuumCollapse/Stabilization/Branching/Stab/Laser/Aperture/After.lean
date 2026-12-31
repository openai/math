module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.ApertureClear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Table
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Far
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.Context
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture

/-!
# Local descriptions of the laser path

Two regimes in the open wedge: WKB at regular points; focusing beams at
nodes. Here we give the conclusions for the fields themselves (as opposed
to linearized solutions), at any fixed path parameter in the working disk.
See Hl.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable [Keys] [Data] [Plan] [Base] [Layout]

def wave (e : Cal.Env) (p : Hy (Cue e)) : Hy MeanFn :=
  ((band e).fn p).u.uncurry

def settings (e : Cal.Env) (p : Hy (Cue e)) : Hy (V 4 → Reduced.Param) :=
  ((Base.show0 e).scene.env ((band e).fn p).u).uncurry

class After [Requested] : Prop where
  far {e : Cal.Env} (he : Requested.valid e)
    {p : Hy (Cue e)} (hp : Ev (‖p‖ < 6))
    {y : V 4} (hy : y ∈ (key e).zone) (hn : y ∉ (key e).fleet.vertices) :
    ∃ r, ∀ᶠ x in 𝓝 y,
      Far.Regular (key e) Reduced.qform (settings e p) (wave e p) r x
  packet {e : Cal.Env} (he : Requested.valid e)
    {p : Hy (Cue e)} (hp : Ev (‖p‖ < 6)) (i : Fin (Base.count e)) :
    Focus.Packet pulse ((key e).context i) (settings e p) (wave e p)
  test {e : Cal.Env} (he : Requested.valid e)
    {p : Hy (Cue e)} (hp : Ev (‖p‖ < 6)) (i : Fin (Base.count e)) :
    Focus.Test pulse ((key e).context i).node
      (((key e).context i).lin (settings e p) (wave e p))

export After (far packet test)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture
