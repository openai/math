module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

/-!
# Earnings on the source

Protocol for the last stage in the dual argument of Hm3 (cf. V.M6).
We will obtain prices at each standard time which
* are bounded on high states, preserve the flow with no feedback,
* behave under period shift with the given twist,
* depend only on the germ in the wedge near the red ray.

These properties should imply zero earnings, i.e. vanishing on all
sufficiently regular states (already at the seam). Identities are up to
negligible errors.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open SmoothBranching.Ultra Filter Topology

abbrev Fee (θ : Turf) := State θ →ₗ[ℝ] ℂ

def till (θ : Turf) : ℝ := θ.S + 1500

/-- Zero slot and vanishing on region in the slice. -/
def Blank {θ : Turf} (x : State θ) (D : Set (V 4)) (t : ℝ) : Prop :=
  x.slots = 0 ∧ ∀ y, tx t y ∈ D → x.pair.1 y = 0 ∧ x.pair.2 y = 0

variable {e : Cal.Env}

namespace Theater

variable (N : Theater e)
abbrev interval := Set.Icc 0 N.P
abbrev poly := N.ω.poly

abbrev High [Tracks] (x : Hy (State e.θ)) (j : ℝ := till e.θ) : Prop :=
  x ≲g[N.poly, stGauge e.θ j] 1

end Theater

structure Earnings [Tracks] (N : Theater e) (p : ℝ → Hy (Fee e.θ)) : Prop where
  tame {t} (ht : t ∈ N.interval) {x : Hy (State e.θ)} (hx : N.High x) :
    ‖p t x‖ ≲[N.poly] 1
  twist {x : Hy (State e.θ)} (hx : N.High x) :
    ‖p 0 x - N.z * p N.P x‖ ≺[N.poly] 1
  free {a b} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ N.P) {s : Hy (Song e.θ)}
    (hs : Ev (N.τ.FlowOn false (Set.Icc a b) s)) (hd : Ev (s.drive = 0))
    (hi : N.High (N.τ.slice a s)) :
    ‖p b (N.τ.slice b s) - p a (N.τ.slice a s)‖ ≺[N.poly] 1
  source {t} (ht : t ∈ N.interval) {x : Hy (State e.θ)} (hx : N.High x)
    {U : Set (V 4)} (hu : U ∈ 𝓝 (N.src t)) (h : Ev (Blank x (N.wedge ∩ U) t)) :
    ‖p t x‖ ≺[N.poly] 1

class EarningsAPI [Booking] [Tracks] : Prop where
  zero {e : Cal.Env} {N : Theater e} (h : booked N)
    {p : ℝ → Hy (Fee e.θ)} (hp : Earnings N p)
    {x : Hy (State e.θ)} (hx : N.High x (e.θ.S + 5000)) :
    ‖p 0 x‖ ≺[N.poly] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual
