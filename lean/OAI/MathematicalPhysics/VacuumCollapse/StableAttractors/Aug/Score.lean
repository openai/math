module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.GameDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Phys
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pull

/-!
# Prescribing the score

Trial plays: given the feed, initial slots and slate, run the slot ODE
on the slab; this also recovers the cusp. The desired slot prescription
is `Game.Tune`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open Source (Config)
open Set Function Filter Topology

variable {c : Config}

namespace Game
variable (g : Game c)

/-- Slate on this stage. -/
abbrev Pad := Slate g.s (letters c) (depth c)

/-- Drive for changing the feed relative to base `p`. -/
abbrev Mic := Drive c g.B g.h

def feed (p : Play c) (u : g.Mic) : Feed ℝ :=
  p.feed + u.send g.move

/-- Preparing plays from drive increment, initial slots and total slate. -/
abbrev Kit := g.Mic × Source.Slots c × g.Pad

def pad (a : ℝ) (q : Play c) : g.Pad :=
  Slate.write _ _ _ a q.G

def kit (p : Play c) (a : ℝ) : g.Kit := (0, p.slots a, g.pad a p)

/-- Assign time-dependent slots to kit parameters. -/
abbrev Assignment := g.Kit → ℝ → Source.Slots c

/-- Trial from slot assignment. -/
def trial (p : Play c) (z : g.Assignment) (u : g.Kit) : Play c where
  toStage := g.s
  feed := g.feed p u.1
  path := (u.2.2.render ∘ Source.unchart (fun t => (z u t).pose), z u)

/-- Agreement test for actual solutions. -/
def Match (p : Play c) (a : ℝ) (u : g.Kit) (q : Play c) : Prop :=
  q.toStage = g.s ∧ q.Solves ∧ q.feed = g.feed p u.1 ∧
    q.slots a = u.2.1 ∧ g.pad a q = u.2.2

end Game

namespace Play

/-- Local linearized coefficients with base settings (no feedback). -/
def fundamental (q : Play c) : Wave.LinearEq ER.IdS :=
  (q.par.base.eWave q.g).align q.phi

open Wave Torus

/-- Cusp after applying a paradifferential operator. -/
def PS (q : Play c) (m : Mode) (A : LinearEq ER.IdS)
    (t : ℝ) : ER.IdS → D 3 :=
  fcrPi (Wave.slice (pds [0, 0] q.cusp) t) -
    m.acc (Wave.slice A t) (ofRealFields (Wave.slice q.cusp t) (Wave.slice (pd 0 q.cusp) t))

end Play

namespace Game

variable (g : Game c)

/-- Hypotheses on a family of linearized wave coefficients, for the
cusp PS propagation. Equality required only near the ray. -/
structure Hears (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ)
    (z : ℋ g.Assignment)
    (A : ℋ (g.Kit → Wave.LinearEq ER.IdS)) : Prop where
  poly (y : ℋ (X 4)) (ht : Ev (y 0 ∈ g.I a)) :
    K.PolyAt c.W (fun x => A x.1 x.2) (g.kit p a, y)
  per (t : ℋ ℝ) (ht : Ev (t ∈ g.I a))
      (u : ℋ g.Kit) (hu : K.Negl (u - g.kit p a)) :
    ∀ r : ℋ ℝ, K.Negl (r-t) →
      Ev (Torus.Per (Wave.slice (A u) r) ∧
        A u =ᶠ[𝓝 (X.cons r Cyl.focus)] (g.trial p z u).fundamental)

/-- Cusp primitive, with state readouts allowed as extra parameters.
This decouples the high spatial regularity from moderate-regularity paths. -/
def song (p : Play c)
    (x : (g.Mic × Source.Slots c × ER.Ten ℝ × ℝ) × X 3) : ER.Ten ℝ :=
  let u := g.feed p x.1.1
  Source.cusp x.1.2.2.1 x.1.2.1 u.rates g.s.L (fun _ => u.profile) x.1.2.2.2 x.2

/-- Hypotheses on the pose projection of a trial assignment.
Used also in proving the remaining hypotheses: all properties of
the projected assignment are established first. -/
structure Intro (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ)
    (z : ℋ g.Assignment) : Prop extends g.Valid K p a where
  capturePose (u : ℋ g.Kit) (hu : K.Negl (u - g.kit p a)) :
    Ev (∀ q, g.Match p a u q → Set.EqOn (g.trial p z u).pose q.pose (g.I a))
  poly_pose (t : ℋ ℝ) (ht : Ev (t ∈ g.I a)) :
    K.PolyAt (11*c.W : ℕ) (fun x => (g.trial p z x.1).pose x.2) (g.kit p a, t)
  time_pose (t : ℋ ℝ) (ht : Ev (t ∈ g.I a)) :
    TimeAt K (layers c) (depth c + 1) (fun u => (g.trial p z u).pose) (g.kit p a) t

/-- A family of trial plays with the slot and pose rendering properties. -/
structure Riff (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ)
    (z : ℋ g.Assignment) : Prop extends g.Intro K p a z where
  init (u : ℋ g.Kit) (hu : K.Negl (u - g.kit p a)) :
    Ev ((g.trial p z u).slots a = u.2.1 ∧
      ∀ t ∈ g.I a, HasDerivAt (g.trial p z u).slots ((g.trial p z u).velocity t) t)
  capture (u : ℋ g.Kit) (hu : K.Negl (u - g.kit p a)) :
    Ev (∀ q, g.Match p a u q → Set.EqOn (g.trial p z u).slots q.slots (g.I a))
  poly_slots (t : ℋ ℝ) (ht : Ev (t ∈ g.I a)) :
    K.PolyAt (9*c.W : ℕ) (fun x => (g.trial p z x.1).slots x.2) (g.kit p a, t)

/-- Riff with cusp regularity. -/
structure Tune (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ)
    (z : ℋ g.Assignment) : Prop extends g.Riff K p a z where
  song (t : ℋ ℝ) (ht : Ev (t ∈ g.I a)) (x : ℋ (X 3)) (hx : K.Modt x) :
    K.PolyAt (9*c.r/10 : ℕ) (g.song p) ((0, p.slots t, p.G (X.cons t Cyl.focus), t), x)
  PS {A : ℋ (g.Kit → Wave.LinearEq ER.IdS)}
      (hA : g.Hears K p a z A) {b : ℋ ℕ} (hb : K.Modt ((2:ℝ)^b)) (t : ℋ ℝ) (ht : Ev (t ∈ g.I a)) :
    let m : ℋ Wave.Mode := .para g.s.cover b
    (∀ u : ℋ g.Kit, K.Negl (u - g.kit p a) →
      ∀ r : ℋ ℝ, K.Negl (r-t) →
      Ev ((Wave.Acc ER.IdS).Has (high c) ((g.trial p z u).PS m (A u) r))) ∧
    K.PolyAt 32 (fun x => (Wave.Acc ER.IdS).pack (high c)
      ((g.trial p z x.1).PS m (A x.1) x.2)) (g.kit p a, t)

end Game

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
