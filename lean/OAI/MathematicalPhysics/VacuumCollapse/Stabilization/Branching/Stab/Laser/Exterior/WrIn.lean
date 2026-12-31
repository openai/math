module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Parade
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Audio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.World
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Exterior profiles before clipping

We use two contracts:

* `Process.API` certifies profiles and linear responses with slow tape;
* `Finale.API` after also producing the oscillatory tape and installing the
  actual setting field.

Here we add the tape and sector criteria and assemble the contracts. This
includes a cut radius for subsequent clipping of sector remainders.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances

open Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open Branching.Stab.Laser.GlobalK (Request)
open Ray.Layout (Suit)

namespace Board

variable {θ : Turf}
variable (B : Board θ) (r dr : Parade θ)

/-- Full sector remainder. -/
def long (K : ℝ) : TenField :=
  B.tail r.l (r.u K) r.cusp

def dlong (K : ℝ) : TenField :=
  B.dTail r.l dr.l (r.u K) r.cusp (r.du dr K) dr.cusp

def full := B.packet r.l r.pages

def fullVar := B.pvar dr.l dr.pages

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [Cusp.Engine]

def Cut (U : Set P) (r : Hy (P → Parade θ)) (d : Hy ℝ) : Prop :=
  B.capsule.Tack B.ω.poly U (fun p => B.full (r p)) d
    (fun p => B.long (r p) B.ω.K) (fun p => B.short (r p).l) 0

def CutVar (z : Hy ℂ) (U : Set P) (r dr : Hy (P → Parade θ))
    (d : Hy ℝ) (q : Hy (P → TenField)) : Prop :=
  B.capsule.TackD B.ω.poly U (fare B.P z)
    (fun p => B.full (r p)) (fun p => B.fullVar (dr p))
    (fun p => B.long (r p) B.ω.K) d (fun p => B.dlong (r p) (dr p) B.ω.K)
    (fun p => B.dshort (r p).l (dr p).l) (fun p => q p ∘ (r p).l.Y ∘ B.X)

end Board

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount]

class SilverAPI [Requested] [Suit] : Prop where
  silver {e} (he : Requested.valid e) : (board e).Silver (Suit.beam e)

variable [Process] [Cusp.Engine]

namespace Process

/-- Background certificates before adding oscillatory tape. -/
structure Audio (e : Cal.Env) : Prop where
  medium : (board e).Medium (disk e) (fun p => (path e p).l)
  tracks : (board e).capsule.Tracks (disk e) (fun p => (board e).muted (path e p).l)
  pair_medium {r : Request e} : Asked r →
    (board e).MediumPair r.twist (disk e) (fun p => (spot r p).l) (fun p i => (pair r p i).l)

class API [Requested] [Suit] : Prop where
  compliant {e} (he : Requested.valid e) : Compliant e (Suit.beam e).φ
  audio {e} (he : Requested.valid e) : Audio e

end Process

variable [Finale]

namespace Finale

structure Able (e : Cal.Env) : Prop where
  play : Ev (∀ p ∈ disk e,
    (board e).capsule.cusp ((board e).full (path e p)) = (path e p).cusp)
  pair_play {r : Request e} : Asked r → Ev (∀ i,
    (board e).capsule.dcusp ((board e).full (path e r.point))
      ((board e).fullVar (response r i)) = (response r i).cusp)
  lock : Ev (∀ p ∈ disk e, Set.EqOn (env e p)
    (board e).τ.tip.env ((board e).sectorAt (path e p).l))
  pair_lock {r : Request e} : Asked r → Ev (∀ i, Set.EqOn (denv r 0 i)
    0 ((board e).sectorAt (path e r.point).l))
  cut : ∃ d : Hy ℝ, (board e).Cut (disk e) (path e) d ∧
    ∀ r : Request e, Asked r → ∃ d' : Hy ℝ, Ev (d ≤ d') ∧
      ∀ i, (board e).CutVar r.twist (disk e) (spot r) (fun p => pair r p i) d'
        (fun _ => rhs r i)

class API [Requested] : Prop where
  valid {e} (he : Requested.valid e) : Valid e
  able {e} (he : Requested.valid e) : Able e

end Finale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
