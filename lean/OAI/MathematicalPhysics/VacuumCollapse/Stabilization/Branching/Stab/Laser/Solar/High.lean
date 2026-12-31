module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.ApertureClear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.Credit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar

open scoped Names

open_stabilization_methods

/-!
# Solar outputs

The laser linear well-posedness campaign also shows stability of some
geometric observables and of the auxiliary waves (C, X).
See Hm, Ho.

Separate contracts in dependency order:

* `Sunrise` at the west fields *before* canonicalization.
* `Morning` after canonicalization.
* `Day` funds the correction (including rough trials).
* `Evening` after correction.
* `Night` after solving for expanding fields.

`Morning` does not rely on control of the detuning map; `Day`
does use high convergence at the rack.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Port.Control Port.Control.Base Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Optics
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable [Base] [Keys] [Requested]

structure Early (e : Cal.Env) (u : Hy (Ground (Ten ℝ))) : Prop where
  studio : Ev (StudioI (show0 e).scene (show0 e).damp (show0 e).k u ⊤ (show0 e).P)
  close (z : Hy (V 4)) (hz : Ev (sp z ∈ ki)) :
    ‖u.uncurry z - (show0 e).u.uncurry z‖ ≺[pulse.sub] 1
  metric (z : Hy (V 4)) (hz : Ev (sp z ∈ ki)) :
    ‖met u z - met (show0 e).u z‖ ≺[pulse.sub] 1
  sensor (z : Hy (V 4)) (hz : Ev (z ∈ (show0 e).setup.locus)) :
    ‖u.j1.uncurry z - (show0 e).u.j1.uncurry z‖ ≺[pulse.sub] 1

class Sunrise [Next.West] : Prop where
  west {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) :
    Early e ((Next.West.arc e).fn p).u

variable [Layout]

structure Sunlit (e : Cal.Env) (u : Hy (Ground (Ten ℝ))) : Prop extends Early e u where
  raw : TendsCOn 0 uf (fun i => (@u i).uncurry) (show0 e).u.uncurry Set.univ
  lite : Bichar.Lite uf (fun i => met (@u i)) (met (show0 e).u) {z | rad (sp z) < 0.133}
  one (z : V 4) (hz : rad (sp z) < 0.5) (h : z ∉ (Layout.fleet e).vertices) :
    TendsCAt 1 uf (fun i => (@u i).uncurry) (show0 e).u.uncurry z

class Morning [Piano] : Prop where
  piano {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) :
    Sunlit e ((Piano.arc e).fn p).u

class Day [Piano] [Booth] [Cusp.Engine] : Prop where
  funds {e : Cal.Env} (he : Requested.valid e) :
    ∃ s : Hy Props, ∀ p : Hy (Cue e), Ev (‖p‖ < 5.4) →
      Credit pulse (show0 e).toTake ((Piano.arc e).fn p).u (Booth.cmd e).rack s

class Evening [FixM] : Prop where
  fixed {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4.5)) :
    Sunlit e ((FixM.arc e).fn p).u

structure Moonlit (e : Cal.Env) (a : Hy (Album e.θ)) : Prop where
  raw : TendsCOn 1 uf (fun i => (@a i).v.uncurry) (show0 e).v.uncurry Set.univ
  armorE : Ev (ArmorE e.θ (show0 e).east a.xi (show0 e).cap a.v (show0 e).P)
  armorI : Ev (((show0 e).east.expand a.xi).output a.v = 0 →
    ArmorI e.θ (show0 e).setup a.band.u (show0 e).P)

class Night [Album.Base] [CutD] [FixM] [Next.East] : Prop where
  east {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4)) :
    Moonlit e ((Door.frame e).fn p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar
