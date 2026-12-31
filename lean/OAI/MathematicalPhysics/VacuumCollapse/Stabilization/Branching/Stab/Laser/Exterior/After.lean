module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Audio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Parade
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Radio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# After profile construction

Criteria on the WKB profiles:

* Accuracy at profile level with averaged sensor feedback.
* Tail limits for the incoming phase and amplitude.

Used when building actual fields and tape. See also `Process.API` for
overall criteria on the profiles and slow modulation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances

open Branching.Stab.Laser.GlobalK (Request)

namespace Board

variable {θ : Turf}
variable (B : Board θ)

abbrev Listens (ψ : Hy B.Limits) (P : Hy B.Airwaves) (r : Hy (Scroll θ)) :=
  B.Hears ψ P (r.w.φ ∘ r.l.Y) (r.w.amp ∘ r.l.YA) (B.stem r.l).J

abbrev ListensPair (z : Hy ℂ) (dψ : Hy B.Limits) (P : Hy B.Airwaves) (r dr : Hy (Scroll θ)) :=
  B.HearsPair z dψ P (r.l.follow dr.l r.w.φ dr.w.φ)
    (r.l.followA dr.l r.w.amp dr.w.amp) ((B.stem r.l).dJ (B.dStem dr.l))

end Board

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount] [Process]
variable {e : Cal.Env}

namespace Process

def profile (e : Cal.Env) : Hy (Cue e → EnvFn) :=
  fun p => env (board e).τ.scene pulse.K⁻¹ (path e p).rep

def spotProfile (r : Request e) : Hy (Cue e → EnvFn) :=
  fun _ => profile e r.point

def dprofile (r : Request e) : Hy (Cue e → Duo EnvFn) :=
  fun _ i => denv (board e).τ.scene pulse.K⁻¹ (path e r.point).rep (response r i).rep +
    actuator r i

structure Ready (e : Cal.Env) : Prop where
  press : (board e).Press (disk e) (path e) (profile e)
  pair_press {r : Request e} : Asked r → (board e).PressPair r.twist (disk e)
    (spot r) (pair r) (spotProfile r) (dprofile r) (fun _ => rhs r)

structure ListenPair (r : Request e) (P : Hy (board e).Airwaves)
    (dψ : Hy (Duo (board e).Limits)) : Prop where
  frequency (j) : (board e).Frequency (disk e) (fun _ => dψ j)
  listen (j) : (board e).ListensPair r.twist (dψ j) P (path e r.point) (response r j)
  pin : r.kind = .pin → Ev (∀ j i l, (board e).fleet.size l < 5 → dψ j i l = 0)

structure Listen (e : Cal.Env) (ψ : Hy (Cue e → (board e).Limits))
    (P : Hy (Cue e → (board e).Airwaves)) : Prop where
  radio : (board e).Radio (disk e) ψ P
  listen (p : Hy (Cue e)) : Ev (p ∈ disk e) → (board e).Listens (ψ p) (P p) (path e p)
  silent : Ev (∀ i l, (board e).fleet.size l < 5 → ∀ t, P 0 i (l, t) = 0)
  pair {r : Request e} : Asked r →
    ∃ dψ : Hy (Duo (board e).Limits), ListenPair r (P r.point) dψ

def Actor (e : Cal.Env) : Prop :=
  ∃ (ψ : Hy (Cue e → (board e).Limits)), ∃ P : Hy (Cue e → (board e).Airwaves), Listen e ψ P

class ReadyAPI [Requested] : Prop where
  ready {e : Cal.Env} (he : Requested.valid e) : Ready e

class ActorAPI [Requested] : Prop where
  actor {e : Cal.Env} (he : Requested.valid e) : Actor e

end Process

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
