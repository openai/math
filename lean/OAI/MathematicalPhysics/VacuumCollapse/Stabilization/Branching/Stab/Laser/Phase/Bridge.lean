module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Helmet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase

/-!
# Nonfocus phase-shift criterion near the red ray

Here we cover a whole halo at once (without restricting the time),
in the actual operator of the `West` arc. This is used both in the
short-slab argument and to isolate certain tail packets in the longer
slab argument. The rough inputs on this operator, including which
profile it sees, are packaged as `RedCert`. See Hm.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ
open Port.Control Port.Control.Base
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

def redHalo [Base] (e : Cal.Env) (x : Hy (V 4)) : Prop :=
  dist (sp x) ((show0 e).ref.s (x 0)).ray.1 ≺ 1

def westCoeff [Keys] [Base] [Next.West] {e : Cal.Env} (p : Hy (Cue e)) :
    Hy (Coeff SymIx) :=
  ((show0 e).scene.lc ((Next.West.arc e).fn p).u).uncurry

section
variable [Keys] [Base] [Next.West] [Aperture.Data] [Fill.Rim]

structure RedCheck {e : Cal.Env} (p : Hy (Cue e)) (x : Hy (V 4)) : Prop where
  base : Substrate (westCoeff p) x
  inside : Ev (x ∈ (Fill.rim e).D (Aperture.view e p) (-1) 0) →
    ‖((show0 e).scene.env ((Aperture.band e).fn p).u).uncurry x‖ ≲ 1 ∧
    Ev (westCoeff p x =
      ((show0 e).scene.lc ((Aperture.band e).fn p).u).uncurry x)
  outside : Ev (x ∉ (Fill.rim e).D (Aperture.view e p) (-1) 0) →
    ‖(westCoeff p x).c‖ ≲ 1

class RedCert [Requested] : Prop where
  check {e : Cal.Env} (he : Requested.valid e)
      {p : Hy (Cue e)} (hp : Ev (‖p‖ < 5.4))
      {x : Hy (V 4)} (hx : redHalo e x) : RedCheck p x
end

/-- Nonfocus criterion near the ray. -/
class RedAPI [Keys] [Base] [Next.West] [Requested] : Prop where
  glow {e : Cal.Env} (he : Requested.valid e)
      {p : Hy (Cue e)} (hp : Ev (‖p‖ < 5.4)) :
    ∃ z : Hy (Glass SymIx), ∀ x : Hy (V 4),
      redHalo e x → Lit pulse (westCoeff p) z x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase
