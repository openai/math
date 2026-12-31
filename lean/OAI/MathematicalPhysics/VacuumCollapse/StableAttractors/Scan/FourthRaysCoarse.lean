module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.Node
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# Broken-ray scanner: coarse path language

A common calculus for interior, annulus and
exterior rays, and for wave path bookkeeping. Coarse paths are built
using the station metric (not the actual metric), with additive absolute
error budgets. Time here is cylinder time. No wave-equation content is
needed for these paths.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

/-- Node at the requested time along ray (future, zero mass). -/
def flow (g : X 4 → Mat 4) (t : ℝ) (a : Node) : Node :=
  (t, Ray.flow g 0 a.t t a.z)

/-- An ideal bend. `remaining` measures time to the far end of its wire. -/
structure Bend where
  pt : X 4
  /-- Velocity along ruling, temporal component 1. -/
  vel : X 4
  /-- Unit spatial covectors swept by the central course. -/
  fan : Set (X 3)
  remaining : ℝ
deriving Inhabited

abbrev Bend.t (b : Bend) : ℝ := b.pt 0

/-- Fixed data used to describe coarse ray paths. -/
structure Scene where
  g : X 4 → Mat 4
  zone : Set (X 4)
  bends : Set Bend

/-- Short approximate station flight. -/
structure Glide (s : Scene) (ε : ℝ) (x y : Node) : Prop where
  left : x.ok
  right : y.ok
  forward : -ε ≤ y.t - x.t
  short : y.t - x.t ≤ 1
  gap : (flow s.g y.t x).gap y ≤ ε
  stays : ∀ u ∈ Set.uIcc x.t y.t, ∃ p ∈ s.zone, dist (flow s.g u x).pt p ≤ ε

/-- Log of absolute pairing with ruling velocity. Uses metric at bend.
Only meaningful away from ruling direction. -/
def label (s : Scene) (b : Bend) (x : Node) : ℝ :=
  x.lf + Real.log (Ray.cov (s.g b.pt) 0 x.dir ⬝ᵥ b.vel)

/-- Transmission at a bend. -/
structure Turn (s : Scene) (ε : ℝ) (b : Bend) (x y : Node) : Prop where
  left : x.ok
  right : y.ok
  mem : b ∈ s.bends
  left_pt : dist x.pt b.pt ≤ ε
  right_pt : dist y.pt b.pt ≤ ε
  left_fan : ∃ p ∈ b.fan, dist x.dir p ≤ ε
  right_fan : ∃ p ∈ b.fan, dist y.dir p ≤ ε
  label : |label s b y - label s b x| ≤ ε

structure Jump (ε : ℝ) (x y : Node) : Prop where
  left : x.ok
  right : y.ok
  gap : x.gap y ≤ ε

/-- Chain of glides and jumps, charging an additive budget.
Jumps away from the zone are permitted. -/
inductive Free (s : Scene) : ℝ → Node → Node → Prop where
  | idle {x : Node} {ε : ℝ} : x.ok → 0 ≤ ε → Free s ε x x
  | step {e f ε : ℝ} {x y z : Node} :
      Free s e x y → (Glide s f y z ∨ Jump f y z) → e + f ≤ ε → Free s ε x z

/-- Like Free, but allowing turns as well. -/
inductive Reach (s : Scene) : ℝ → Node → Node → Prop where
  | free {ε : ℝ} {x y : Node} : Free s ε x y → Reach s ε x y
  | step {e f g ε : ℝ} {x u v y : Node} {b : Bend} :
      Reach s e x u → Turn s f b u v → Free s g v y → e + f + g ≤ ε → Reach s ε x y

/-- Glide, with power-small budget. -/
def PGlide (s : ℋ Scene) (x y : ℋ Node) : Prop :=
  ∃ ε : ℋ ℝ, ¬ (Ep.K.Lo 0 ε) ∧ Ev (Glide s ε x y)

/-- Turn, with power-small budget. -/
def PTurn (s : ℋ Scene) (b : ℋ Bend) (x y : ℋ Node) : Prop :=
  ∃ ε : ℋ ℝ, ¬ (Ep.K.Lo 0 ε) ∧ Ev (Turn s ε b x y)

/-- Jump, with power-small budget. -/
def PJump (x y : ℋ Node) : Prop :=
  ∃ ε : ℋ ℝ, ¬ (Ep.K.Lo 0 ε) ∧ Ev (Jump ε x y)

/-- Free, with power-small budget. -/
def PFree (s : ℋ Scene) (x y : ℋ Node) : Prop :=
  ∃ ε : ℋ ℝ, ¬ (Ep.K.Lo 0 ε) ∧ Ev (Free s ε x y)

/-- Reach, with power-small budget. -/
def PReach (s : ℋ Scene) (x y : ℋ Node) : Prop :=
  ∃ ε : ℋ ℝ, ¬ (Ep.K.Lo 0 ε) ∧ Ev (Reach s ε x y)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
