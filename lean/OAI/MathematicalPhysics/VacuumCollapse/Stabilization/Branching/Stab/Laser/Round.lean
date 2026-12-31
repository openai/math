module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

open scoped Names

open_stabilization_methods

/-!
# A round of approximate solutions

Here we record which fields are global, which laws are local, and the
regularity maintained through the stages of the approximate construction.
The equation, in particular, is only imposed on a designated spacetime
zone. One has global control of the acceleration defect (an extension
from that zone).

These requirements apply to both genuine first derivatives on a parameter
disk, and nilpotent variations (at unit twists). We use linearized variations
of the *same* consistency: e.g. playback occurs here as **tangent** playback
with both a variation of the tip data and a direct page source.

See in particular Hl3.1.
-/

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

namespace Band

variable {θ : Turf}

/-- Periodicity of the fields. -/
structure Time (P : ℝ) (b : Band θ) : Prop where
  source : Function.Periodic b.source P
  u : Function.Periodic b.u P
  slots : Function.Periodic b.slots P

structure Twist (P : ℝ) (z : ℂ) (c : Cx (Band θ)) : Prop where
  source (w : ℂ) (t : ℝ) : (c w).source (t+P) = (c (w*z)).source t
  u (w : ℂ) (t : ℝ) : (c w).u (t+P) = (c (w*z)).u t
  slots (w : ℂ) (t : ℝ) : (c w).slots (t+P) = (c (w*z)).slots t

/-- Exact copy (typically at the origin of parameters); agreement of the
field only on the zone. -/
structure Copy (b c : Band θ) (zone : Set (V 4)) : Prop where
  source : b.source = 0
  page : b.page = c.page
  slots : b.slots = c.slots
  u : EqOn b.u.uncurry c.u.uncurry zone

/-- Global bounds. The source is negligible, not just polynomial. -/
structure Ringing (R : ℝ) (n : ℕ) (b : Hy (Band θ)) : Prop where
  per : Ev (b.u.Per univ)
  per_source : Ev (b.source.Per univ)
  box : Ev (Function.support b.page ⊆ Page.box R)
  page (m : ℕ) : b.page ≲g[pulse.poly, Page.gauge m] 1
  source : b.source ≺₀g[pulse.poly, Ground.Iso n univ] 1
  u : b.u ≲g[pulse.poly, Ground.Iso θ.sound univ] 1
  slots : b.slots ≲g[pulse.poly, Gauge.ofNorm.cube θ.pitch univ] 1

variable [Cusp.Engine]

/-- Quality at an approximate station. -/
structure Chair (τ : Take θ) (R : ℝ) (n : ℕ) (b : Hy (Band θ))
    (zone : Hy (Set (V 4))) : Prop extends Ringing R n b where
  reg : Ev ((b.take τ).tip.Reg τ.cut univ)
  law : Ev ((b.take τ).tip.Law univ)
  foot : Ev ((b.take τ).Foot univ)
  rem : (b.take τ).rem ≲g[pulse.poly, Ground.Iso n univ] 1
  eqn : Ev (EqOn (b.take τ).F.uncurry b.source.uncurry zone)

section tangent

def repeats (b : Band θ) : ℤ → Page := fun _ => b.tape

def whirl (z : ℂ) (c : Cx (Band θ)) (w : ℂ) : ℤ → Page :=
  fun k => (c (w * z^k)).tape

def beat (b : Band θ) : Cusp.Input θ := (0, 0, b.u, b.slots)

def dcusp (τ : Take θ) (b : Band θ) (pages : ℤ → Page) : Ground (Ten ℝ) :=
  τ.tip.dplay b.beat τ.cut τ.P (fun _ => τ.tape) pages

def drem (τ : Take θ) (b : Band θ) (pages : ℤ → Page) : Ground (Ten ℝ) :=
  b.u - b.dcusp τ pages

/-- Quality at a variation. -/
structure Follow (t : Hy (Take θ)) (R : ℝ) (n : ℕ) (b : Hy (Band θ))
    (pages : Hy (ℤ → Page)) (zone : Hy (Set (V 4))) : Prop extends Ringing R n b where
  law : Ev (t.tip.DLaw b.beat univ)
  rem : b.drem t pages ≲g[pulse.poly, Ground.Iso n univ] 1
  eqn : Ev (EqOn (t.dF b.u).uncurry b.source.uncurry zone)

end tangent
end Band

section

variable [Keys] [Cusp.Engine] {e : Cal.Env}

/-- Round quality through order `n` over the parameter disk of radius `r`. -/
structure Round (τ : Take e.θ) (R : ℝ) (a : Arc e (Band e.θ)) (r : ℝ) (n : ℕ)
    (zone : Hy (Cue e) → Hy (Set (V 4))) (order : ℕ := e.θ.sound) : Prop where
  u_jets : Ev (Jets (Ground.Iso order univ) (Metric.ball 0 r)
    (fun p => (a.fn p).u) (fun p v => (a.vel p v).u))
  slots_jets : Ev (Jets (Gauge.ofNorm.cube e.θ.pitch univ) (Metric.ball 0 r)
    (fun p => (a.fn p).slots) (fun p v => (a.vel p v).slots))
  page_jets (m : ℕ) : Ev (Jets (Page.gauge m) (Metric.ball 0 r)
    (fun p => (a.fn p).page) (fun p v => (a.vel p v).page))
  source_jets : Ev (Jets (Ground.Iso n univ) (Metric.ball 0 r)
    (fun p => (a.fn p).source) (fun p v => (a.vel p v).source))
  chair (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Band.Chair τ R n (a.fn p) (zone p)
  time (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (Band.Time τ.P (a.fn p))
  vel (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (v : Hy (Cue e)) (hv : ‖v‖ ≲ 1) :
    Band.Follow ((a.fn p).take τ) R n (a.vel p v) (a.vel p v).repeats (zone p)
  vel_time (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (v : Hy (Cue e)) (hv : ‖v‖ ≲ 1) :
    Ev (Band.Time τ.P (a.vel p v))
  nil (p : Hy (Cue e)) (hp : Ev (‖p‖ < r))
    (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Band.Follow ((a.fn p).take τ) R n (a.nil p z i w) (Band.whirl z (a.nil p z i) w) (zone p)
  twist (p : Hy (Cue e)) (hp : Ev (‖p‖ < r))
    (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev (Band.Twist τ.P z (a.nil p z i))

namespace Round

variable {τ : Take e.θ} {R : ℝ} {a : Arc e (Band e.θ)} {r : ℝ} {n order : ℕ}
  {zone : Hy (Cue e) → Hy (Set (V 4))}

theorem pre (h : Round τ R a r n zone order) {t : Tilt e} {r' : ℝ} (ht : t.Good r' r) :
    Round τ R (a.pre t) r' n (fun p => zone (t.fn p)) order where
  u_jets := (h.u_jets.and (ht.jets.and ht.maps)).mono fun ⟨h, hj, hm⟩ => h.comp hj hm
  slots_jets := (h.slots_jets.and (ht.jets.and ht.maps)).mono fun ⟨h, hj, hm⟩ => h.comp hj hm
  page_jets m := ((h.page_jets m).and (ht.jets.and ht.maps)).mono fun ⟨h, hj, hm⟩ => h.comp hj hm
  source_jets := (h.source_jets.and (ht.jets.and ht.maps)).mono fun ⟨h, hj, hm⟩ => h.comp hj hm
  chair _ hp := h.chair _ (ht.lt _ hp)
  time _ hp := h.time _ (ht.lt _ hp)
  vel _ hp _ hv := h.vel _ (ht.lt _ hp) _ (ht.safe _ _ hp hv)
  vel_time _ hp _ hv := h.vel_time _ (ht.lt _ hp) _ (ht.safe _ _ hp hv)
  nil _ hp := h.nil _ (ht.lt _ hp)
  twist _ hp := h.twist _ (ht.lt _ hp)

theorem shrink (h : Round τ R a r n zone order) {r' : ℝ} (le : r' ≤ r) :
    Round τ R a r' n zone order :=
  h.pre (.id le)

/-- Canonical representatives in the whole shrinking chamber. -/
structure House (τ : Take e.θ) (R : ℝ) (a : Arc e (Band e.θ)) (r : ℝ) : Prop extends
    Round τ R a r (e.θ.S + 7000 * e.θ.B) (fun _ => sp ⁻¹' Ha.ki) (e.θ.sound - 100) where
  fits (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (Ha.shopI.FitsOn univ (a.fn p).u)
  vel_fits (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (v : Hy (Cue e)) (hv : ‖v‖ ≲ 1) :
    Ev (Ha.shopI.FitsOn univ (a.vel p v).u)
  nil_fits (p : Hy (Cue e)) (hp : Ev (‖p‖ < r))
    (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Ev (Ha.shopI.FitsOn univ (a.nil p z i w).u)

theorem House.pre (h : House τ R a r) {t : Tilt e} {r' : ℝ} (ht : t.Good r' r) :
    House τ R (a.pre t) r' where
  toRound := h.toRound.pre ht
  fits _ hp := h.fits _ (ht.lt _ hp)
  vel_fits _ hp _ hv := h.vel_fits _ (ht.lt _ hp) _ (ht.safe _ _ hp hv)
  nil_fits _ hp := h.nil_fits _ (ht.lt _ hp)

end Round

end

/-! ## Transport under patching -/

namespace Band

/-- Agreement of the slot data and tip jets; sufficient regularity for the
difference. The data for an actual patch also specify a new zone and establish
the equation on it. -/
structure Patch {θ : Turf} (t : Hy (Take θ)) (n : ℕ) (b c : Hy (Band θ)) : Prop where
  page : Ev (c.page = b.page)
  slots : Ev (c.slots = b.slots)
  tip : Ev (∀ y, ∀ k ≤ Cusp.buffer θ,
    iteratedFDeriv ℝ k c.u.uncurry (t.tip.tip y) =
    iteratedFDeriv ℝ k b.u.uncurry (t.tip.tip y))
  diff : c.u - b.u ≲g[pulse.poly, Ground.Iso n univ] 1
  source : c.source ≺₀g[pulse.poly, Ground.Iso n univ] 1
  per : Ev (c.u.Per univ)
  per_source : Ev (c.source.Per univ)

class ChangeAPI [Cusp.Engine] : Prop where
  chair_change {θ : Turf} {τ : Take θ} {R : ℝ} {n n' : ℕ} {b c : Hy (Band θ)}
    {z z' : Hy (Set (V 4))}
    (hb : Chair τ R n b z) (hv : θ.Valid) (hp : 0 < τ.P) (h : θ.sound ≤ n') (h' : n' ≤ n)
    (p : Patch (b.take τ) n' b c)
    (eqn : Ev (EqOn (c.take τ).F.uncurry c.source.uncurry z')) :
    Chair τ R n' c z'
  follow_change {θ : Turf} {τ : Take θ} {R : ℝ} {n n' : ℕ} {b c b₁ c₁ : Hy (Band θ)}
    {pages pages' : Hy (ℤ → Page)} {z z₁ z' : Hy (Set (V 4))}
    (hb : Chair τ R n b z) (hb₁ : Follow (b.take τ) R n b₁ pages z₁)
    (hv : θ.Valid) (hp : 0 < τ.P) (h : θ.sound ≤ n') (h' : n' ≤ n)
    (p : Patch (b.take τ) n' b c) (p₁ : Patch (b.take τ) n' b₁ c₁) (ht : Ev (pages' = pages))
    (eqn : Ev (EqOn ((c.take τ).dF c₁.u).uncurry c₁.source.uncurry z')) :
    Follow (c.take τ) R n' c₁ pages' z'

export ChangeAPI (chair_change follow_change)

end Band

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
