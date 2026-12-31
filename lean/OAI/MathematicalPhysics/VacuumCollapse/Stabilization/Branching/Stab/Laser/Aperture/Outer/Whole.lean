module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserApertureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.ApertureClear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Layout
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture

open scoped Names

open_stabilization_methods

/-!
# Exterior and glued paths

Before merging interior solutions we have an exterior path solving only
on the clear part of the zone. We have agreement on that part after merger.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

open GlobalK Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray

variable [Keys]

/-- Exterior candidates before overwriting the diamonds. -/
class Outer where
  path (e : Cal.Env) : Hy (Cue e → Band e.θ)
  response {e} (r : Request e) : Hy (Cx (Band e.θ))
  view (e : Cal.Env) : Hy (Cue e → Wedge.View)
  bforce {e} (r : Request e) : Hy (Cx (Ground (Ten ℝ)))

namespace Outer

variable [Plan] [Album.Base] [Base] [Layout] [Outer] {e : Cal.Env}

def paid (r : Request e) : Hy (Cx (Ground (Ten ℝ))) :=
  if r.border then bforce r else r.force

def arc (e : Cal.Env) : Arc e (Band e.θ) where
  fn := path e
  vel _ _ := 0
  nil p z i := response (.nil p z i)

def zone (e : Cal.Env) : Hy (Cue e → Set (V 4)) :=
  fun p => (Plan.mold e).D (Outer.view e p) 1 1

def outside (e : Cal.Env) : Hy (Cue e → Set (V 4)) :=
  fun p => zone e p ∩ (Layout.fleet e).clear

def patch (e : Cal.Env) (i : Fin (Base.count e)) : Set (V 4) :=
  (Layout.fleet e).diamond i (7 * Layout.L e)

def visible (e : Cal.Env) : Set (V 4) :=
  (Layout.fleet e).clear ∩ (sp ⁻¹' Ha.cube)

structure Due (r : Request e) : Prop where
  good : r.Good (Album.Base.R e)
  linear : r.kind ≠ .nonlinear
  disk : Ev (‖r.point‖ < 6)

variable [Cusp.Engine]

local notation "τ" e:arg => Run.toTake (Show.toRun (Base.show0 e))
local notation "cost" e:arg => (Album.Base.venue e + 4)

structure Site (p : Hy (Cue e)) : Prop where
  contains : Ev (∀ i x k, x - (Layout.fleet e).step k ∈ patch e i → x ∈ zone e p)
  central : Ev (zone e p ⊆ sp ⁻¹' Ha.cube)
  tip : Ev (∀ t, ((path e p).take (τ e)).tip.tip t ∈ visible e)
  spot (i) (x : Hy (V 4)) (hx : Ev (x ∈ patch e i)) :
    JetAt pulse.poly (order e.θ + 20) 1 (fun (q,y) => (path e q).u.uncurry y) (p,x)

structure Good (e : Cal.Env) : Prop where
  cradle : Cradle (τ e) (cost e) (path e) 6 (outside e)
  copy : Ev (Band.Copy (path e 0) (Album.Base.zero e).band (outside e 0))
  site (p : Hy (Cue e)) (hp : Ev (‖p‖ < 6)) : Site p
  answer (r : Request e) (hr : Due r) :
    Answer ((path e r.point).take (τ e)) (cost e) (outside e r.point)
      r.kind r.twist (paid r) r.act (response r)
  target (r : Request e) (hr : Due r) :
    Request.TargetOK (Base.show0 e) r.twist (paid r) r.act
  diamond (r : Request e) (hr : Due r) (i) :
    Ev (∀ z, Set.EqOn ((paid r) z).uncurry (r.force z).uncurry
      ((Layout.fleet e).diamond i (15 * Layout.L e)))
  spot (r : Request e) (hr : Due r) (w : Hy ℂ) (hw : ‖w‖ ≲ 1)
    (i) (x : Hy (V 4)) (hx : Ev (x ∈ patch e i)) :
    JetAt pulse.poly (order e.θ + 20) 1 (response r w).u.uncurry x
  source (r : Request e) (hr : Due r) (w : Hy ℂ) (hw : ‖w‖ ≲ 1)
    (i) (x : Hy (V 4)) (hx : Ev (x ∈ patch e i)) :
    Ev (ContDiffAt ℝ (order e.θ) (response r w).source.uncurry x) ∧
    jnorm (order e.θ) (response r w).source.uncurry x ≺₀[pulse.poly] 1
  away (p : Hy (Cue e)) (hp : Ev (‖p‖ < 6)) (x : Hy (V 4))
    (hx : Ev (rad (sp x) ≤ 0.134))
    (hd : ¬ dist (sp x) ((Base.show0 e).ref.s (x 0)).ray.1 ≺ 1) :
    JetAt pulse.poly (order e.θ + 1) 1 (fun (q,y) => (path e q).u.uncurry y) (p,x) ∧
    ∀ z : Hy ℂ, Ev (‖z‖ = 1) → ∀ (i : OKey e) (w : Hy ℂ), ‖w‖ ≲ 1 →
      JetAt pulse.poly (order e.θ) 1 ((arc e).nil p z i w).u.uncurry x

class API [Requested] : Prop where
  good {e : Cal.Env} (he : Requested.valid e) : Good e

export Outer.API (good)

variable [Data]

structure Agree (e : Cal.Env) (b c : Band e.θ) : Prop where
  page : b.page = c.page
  slots : b.slots = c.slots
  u : EqOn b.u.uncurry c.u.uncurry (visible e)
  source : EqOn b.source.uncurry c.source.uncurry (visible e)

structure Tie (p : Hy (Cue e)) : Prop where
  fn : Ev (Agree e ((band e).fn p) (path e p))
  env : Ev ((τ e).scene.env ((band e).fn p).u = (τ e).scene.env (path e p).u)
  cusp : Ev ((((band e).fn p).take (τ e)).cusp = ((path e p).take (τ e)).cusp)
  nil (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Ev (Agree e ((band e).nil p z i w) ((arc e).nil p z i w))
  denv (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Ev ((τ e).scene.denv ((band e).fn p).u ((band e).nil p z i w).u =
      (τ e).scene.denv (path e p).u ((arc e).nil p z i w).u)
  close (i) (x : Hy (V 4)) (hx : Ev (x ∈ patch e i)) :
    ‖((band e).fn p).u.uncurry x - (τ e).u.uncurry x‖ ≺ 1

class Link [Requested] : Prop where
  view_eq (e : Cal.Env) [UIdx] : Aperture.view e = Outer.view e
  tie {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 6)) :
    Tie p
  answer {e : Cal.Env} (he : Requested.valid e) {r : Request e} (hr : Due r) :
    ∃ d, Answer (((band e).fn r.point).take (τ e)) (cost e) (Aperture.zone e r.point)
      r.kind r.twist (paid r) r.act d ∧
      ∀ w : Hy ℂ, ‖w‖ ≲ 1 → Ev (Agree e (d w) (response r w))

export Link (view_eq tie)

end Outer

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture
