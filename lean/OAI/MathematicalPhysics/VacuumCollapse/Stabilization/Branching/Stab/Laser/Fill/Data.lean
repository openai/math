module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Helmet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Round
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

/-!
# The filled wedge

In Hn2 we continue a round of laser stations across the barrier in a
tiny patch near the red ray. Here are the data gained at that step:

* The new persistent wedge cap is from a second mold (`rim`, type
  declared earlier). It cuts strictly closer to the horizon; we don't
  need round quality on the entire old cap.
* The new round is valid on the cap and agrees with the old on the
  refined wedge, with exact agreement of all auxiliary data not being
  continued (slots, wire environment, sources etc.).
* In the added region there is **no fast profile**; we have first-order
  agreement with the ordinary Eulerian guide through many derivatives.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

set_option genSizeOf false
set_option genInjectivity false

class Data [Keys] where
  arc (e : Cal.Env) : Arc e (Band e.θ)

export Data (arc)

/-- Order of the outgoing round. -/
def order (θ : Turf) : ℕ := θ.S + 9000 * θ.B

section

variable {θ : Turf}

/-- Data agreement. -/
structure Same (zone : Set (V 4)) (b b' : Band θ) : Prop where
  u : EqOn b.u.uncurry b'.u.uncurry zone
  page : b.page = b'.page
  slots : b.slots = b'.slots
  source : b.source = b'.source

/-- First order agreement with the guide at a point. -/
structure Leading (b : Hy (Band θ)) (g : Hy (Album θ)) (x : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ ↑(θ.S / 20) (b.u - g.band.u).uncurry x)
  tiny : jnorm (θ.S / 20) (b.u - g.band.u).uncurry x ≺ pulse.σ

end

variable [Keys] [Album.Base] {e : Cal.Env}

/-- Agreement and new-region estimate at one parameter.

Wedge of agreement: same barrier, tighter cap. Agreement needn't hold
on all of the original wedge. -/
structure Extension (τ : Take e.θ) (N : Mold) (c : Hy View)
    (old new : Arc e (Band e.θ)) (p : Hy (Cue e)) : Prop where
  same : Ev (Same (N.D c 2 0) (new.fn p) (old.fn p))
  env : Ev (τ.scene.env (new.fn p).u = τ.scene.env (old.fn p).u)
  same_grad (s : Sting e) (hs : s.Good) :
    Ev (Same (N.D c 2 0) (new.grad p s) (old.grad p s))
  denv (s : Sting e) (hs : s.Good) :
    Ev (τ.scene.denv (new.fn p).u (new.grad p s).u =
      τ.scene.denv (old.fn p).u (old.grad p s).u)
  leading (x : Hy (V 4)) (hx : Ev (x ∈ N.cap 2 \ N.D c 2 0)) :
    Leading (new.fn p) ((Album.guide e).fn p) x
  leading_grad (s : Sting e) (hs : s.Good) (x : Hy (V 4))
      (hx : Ev (x ∈ N.cap 2 \ N.D c 2 0)) :
    Leading (new.grad p s) ((Album.guide e).grad p s) x

/-- Exit certificate. The new cap and arc are explicit arguments,
so the same predicate can be used before choosing the witnesses. -/
structure Grown [Cusp.Engine]
    (τ : Take e.θ) (R : Ref e.θ.a)
    (M N : Mold) (c : Hy (Cue e → View))
    (old new : Arc e (Band e.θ)) : Prop where
  built : N.Built R
  refines : N.Refines M
  small (x) : N.f x ≤ 2 → SmoothBranching.rad (sp x) < 0.122
  locus : τ.setup.locus ⊆ N.D R.view (-2) (-2)
  locus_current (p : Hy (Cue e)) (hp : Ev (‖p‖ < 6)) :
    Ev (τ.setup.locus ⊆ N.D (c p) (-2) (-2))
  round : Round τ (Album.Base.venue e + 4) new 6 (order e.θ) (fun _ => N.cap 2)
  copy : Ev (Band.Copy (new.fn 0) (Album.Base.zero e).band (N.cap 2))
  away : NearAway R (new.map (flatten.comp Band.u)) 6 (order e.θ)
  extension (p : Hy (Cue e)) (hp : Ev (‖p‖ < 6)) :
    Extension τ N (c p) old new p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
