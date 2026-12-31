module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Request
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Band
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserPlan
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Helmet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Laser path after gluing

We merge interior and exterior fields. This yields a nonlinear path,
nilpotent solutions and responses to forcing and actuator targets, to
negligible error across the whole wedge (Hl). This file records equation and
consistency properties. Additional structure like far-field profiles and
focusing tests is recorded separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Laser.Aperture
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

open GlobalK Port.Control

section Responses

variable {θ : Turf}
local notation "Q" => Cx (Ground (Ten ℝ))
local notation "M" => Cx (Ground Reduced.Param)

section
open scoped VacuumCollapse.Extensions.Matrix
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- Induced change in residual by perturbing just the wired parameters. -/
def _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.extra (τ : Take θ) (m : Ground Reduced.Param) : Ground (Ten ℝ) :=
  fun t x => fderiv ℝ Reduced.form.resid (τ.scene.state τ.u t x) (m t x, 0)

@[simp] lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.extra_zero (τ : Take θ) : τ.extra 0 = 0 :=
  funext fun _ => funext fun _ => map_zero (fderiv ℝ Reduced.form.resid _)

end

variable [Cusp.Engine]

/-- Answer to a request. The page can act as a control except when pinned.
For pinned twists field estimates are local in time. -/
structure Answer (t : Hy (Take θ)) (R : ℝ) (zone : Hy (Set (V 4)))
    (k : Kind) (z : Hy ℂ) (q : Hy Q) (m : Hy M) (d : Hy (Cx (Band θ))) : Prop where
  twist : Ev (Band.Twist t.P z d)
  page : k = .pin → Ev (∀ w, (d w).page = 0)
  follow (w : Hy ℂ) (hw : ‖w‖ ≲ 1) (hk : k ≠ .pin) :
    Band.Follow t R (order θ) (d w) (Band.whirl z d w) ∅
  stint (w : Hy ℂ) (hw : ‖w‖ ≲ 1) (hk : k = .pin) :
    Band.Stint t R (order θ) (d w) (Band.whirl z d w) ∅
  eqn (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Ev (EqOn (t.dF (d w).u + pulse.a ^ 4 • t.extra (m w)).uncurry
      ((d w).source + pulse.a ^ 4 • q w).uncurry zone)

lemma Answer.homogeneous {t : Hy (Take θ)} {R : ℝ} {zone : Hy (Set (V 4))}
    {k : Kind} {z : Hy ℂ} {d : Hy (Cx (Band θ))}
    (a : Answer t R zone k z 0 0 d)
    (w : Hy ℂ) (hw : ‖w‖ ≲ 1) (hk : k ≠ .pin) :
    Band.Follow t R (order θ) (d w) (Band.whirl z d w) zone :=
  { a.follow w hw hk with
    eqn := (a.eqn w hw).mono fun h => by
      change EqOn (t.dF _ + pulse.a ^ 4 • t.extra 0).uncurry
        ((d w).source + pulse.a ^ 4 • (0 : Ground (Ten ℝ))).uncurry _ at h
      rwa [Take.extra_zero, smul_zero, add_zero, add_zero] at h }

end Responses

variable [Keys] [Plan] [Data]

/-- Zone for equation on current wedge. -/
def zone (e : Cal.Env) : Hy (Cue e → Set (V 4)) :=
  fun p => (Plan.mold e).D (view e p) 1 1

variable [Album.Base] [Base] [Cusp.Engine]

local notation "τ" e:arg => Run.toTake (Show.toRun (Base.show0 e))
local notation "R" e:arg => (Album.Base.venue e + 4)

structure Good (e : Cal.Env) : Prop where
  round : Round (τ e) (R e) (band e) 6 (order e.θ) (fun p => zone e p)
  copy : Ev (Band.Copy ((band e).fn 0) (Album.Base.zero e).band (zone e 0))
  cradle : Cradle (τ e) (R e) (band e).fn 6 (zone e)
  recorded : Recorded (τ e) (band e) 6
  away : Fill.NearAway (Base.show0 e).ref
    ((band e).map (Fill.flatten.comp Band.u)) 6 (order e.θ)
  control {p : Hy (Cue e)} {z : Hy ℂ} {q m}
    (hp : Ev (‖p‖ < 6)) (hz : Ev (‖z‖ = 1)) (ht : Request.TargetOK (Base.show0 e) z q m) :
    ∃ d, Answer (((band e).fn p).take (τ e)) (R e) (zone e p) .control z q m d
  pin {p : Hy (Cue e)} {z : Hy ℂ} {q m}
    (hp : Ev (‖p‖ < 6)) (hz : Ev ((τ e).Pinning (Album.Base.R e) p.1 z false))
    (ht : Request.TargetOK (Base.show0 e) z q m) :
    ∃ d, Answer (((band e).fn p).take (τ e)) (R e) (zone e p) .pin z q m d

class API [Requested] : Prop where
  good {e : Cal.Env} (he : Requested.valid e) : Good e

export API (good)

end

end Laser.Aperture

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
