module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Column
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.MatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord

/-!
# Specs for matching a pair
-/

@[expose] public section
noncomputable section

/-!
## The local pair solve

Paper I §§R, ZB. For a fixed match at infinity of Paper II, we will
construct an operator matching the two column ends. It has controlled
cost at sufficiently large depths. This file specifies that operator;
its existence proof (implicit function theorem) is separate.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Two.Final (Access Loc Param)
open Three (TerminalSite Dim Knobs scaleL)
open Two.Final.Match Geographic NC Filter
open scoped FastNormed FastBox FastCoord

namespace FastMatch
/-- For common use within this proof; standard structures. -/
scoped instance (d : ℕ) : FastBox (Center d) := {}

scoped instance (priority := 1001) (d : ℕ) : Coord (Center d) := inferInstance
end FastMatch
open scoped FastMatch

/-- Two ends of a flight. -/
inductive Slot
| near
| far
  deriving DecidableEq

instance : Fintype Slot where
  elems := ⟨[Slot.near, .far], by simp⟩
  complete a := by cases a <;> simp

abbrev Both (E : Type*) := E × E

namespace Slot
variable {E : Type*} (s : Slot)

def get (z : Both E) : E :=
  match s with
  | .near => z.1
  | .far => z.2

@[simp] theorem near_get (z : Both E) : near.get z = z.1 := rfl
@[simp] theorem far_get (z : Both E) : far.get z = z.2 := rfl

theorem dist_get_le [PseudoMetricSpace E] (x y : Both E) :
    dist (s.get x) (s.get y) ≤ dist x y := by
  cases s <;> simp [Prod.dist_eq]

theorem dist_le [PseudoMetricSpace E] {x y : Both E} {r : ℝ}
    (h : ∀ s : Slot, dist (s.get x) (s.get y) ≤ r) : dist x y ≤ r := by
  rw [Prod.dist_eq]
  exact max_le (h near) (h far)
end Slot

open Slot

def both {E : Type*} (f : Slot → E) : Both E := (f .near, f .far)

@[simp] theorem Slot.get_both {E : Type*} (s : Slot) (f : Slot → E) : s.get (both f) = f s := by
  cases s <;> rfl

/-- Data at a test. -/
structure Test (D : Dim) where
  site : Slot → TerminalSite D
  acc : Slot → Access D.d
  flip : Slot → Bool
  speeds : Both ℝ
  twist : ℝ

namespace Test

variable {D : Dim} {d : ℕ} (T : Test D)

/-! ### Inputs and outputs -/

/-- Requested speeds, near ray in far geographic frame, and far area in that frame. -/
abbrev Goal (d : ℕ) := Both ℝ × V d × ℝ

/-- Goal and column parameters, and both wide placements.
(The latter need less precision.) -/
abbrev Ask (d : ℕ) := (Goal d × Both Param) × Both (Root d)

/-- Narrow vectors and twist. -/
abbrev Seek (d : ℕ) := Both (Root d) × ℝ

/-- Result includes also both orbit readings and Λ yaw offsets. -/
abbrev Answer (d : ℕ) := (Seek d × Both (Orbit d)) × Both ℝ

def ask : Ask D.d :=
  (((T.speeds, axis D.d 0, 0), both (fun s => (T.site s).plant.p)),
    both fun s => (T.site s).band (T.acc s).out)

def seek : Seek D.d := (both (fun s => (T.acc s).X), T.twist)

def orbits (X : Both (Root D.d)) : Both (Orbit D.d) :=
  both fun s => (T.acc s).orbit (T.site s).plant (s.get X)

def ideal : Seek D.d × Both (Orbit D.d) := (T.seek, T.orbits T.seek.1)

def loc (s : Slot) (q : Ask d) (x : Seek d) : Loc d :=
  (s.get q.1.2, s.get q.2, s.get x.1)

@[simp] theorem loc_ask (s : Slot) :
    loc s T.ask T.seek = (T.site s).center (T.acc s) := by
  cases s <;> rfl

/-- Change of shape from near to far frame. -/
def carry (v : V d) (t : ℝ) (c : Center d) : Center d :=
  let y := stereo (swivel d t c)
  let S := shortestRot (axis d 0) v
  stereoInv (S y.1, S y.2)

def index (l n : ℕ) : Slot → ℕ
  | .near => n
  | .far => n + l

/-- Conclusions required on a single match. -/
structure Solved (l n : ℕ) (q : Ask D.d) (y : Answer D.d) : Prop where
  narrow (s : Slot) : dist (s.get y.1.1.1) (T.acc s).X ≤ (T.site s).rad (T.acc s) / 2
  orbit (s : Slot) :
    s.get y.1.2 = ((T.site s).read (T.acc s) (index l n s) (loc s q y.1.1)).1.1
  yaw (s : Slot) :
    s.get y.2 = ((T.site s).read (T.acc s) (index l n s) (loc s q y.1.1)).2
  speed (s : Slot) : (s.get y.1.2).1 = s.get q.1.1.1
  shape :
    carry q.1.1.2.1 y.1.1.2 (reflect _ (T.flip .near) y.1.2.1.2) =
      reflect _ (T.flip .far) y.1.2.2.2
  area : axial (T.flip .far) y.1.1.2 y.1.2.2 = q.1.1.2.2

/-- Input neighborhood at cost K. -/
def patch (K : ℝ) := Metric.ball T.ask K⁻¹

/-- The procedure, and a constant controlling it. -/
structure Proc (D : Dim) where
  answer : ℕ → Ask D.d → Answer D.d
  cost : ℝ

/-- Column error scale. -/
def lag (k : Knobs) (n : ℕ) := scaleL n ^ (-k.b)
/-- Fee allowed on yaw offsets. -/
def fee (k : Knobs) (n : ℕ) := scaleL n ^ (0.0001 * k.A)

/-- On a patch of inputs, the procedure solves at size index n.
Recovered seek-and-orbit data are close to test readings, charging
only column lag and non-placement input errors. Also we have Lipschitz
bounds on these data, and bounds for yaw (these can grow with n). -/
structure Works (k : Knobs) (l : ℕ) (P : Proc D) (n : ℕ) : Prop where
  solves : ∀ q ∈ T.patch P.cost, T.Solved l n q (P.answer n q)
  close : ∀ q ∈ T.patch P.cost,
    dist (P.answer n q).1 T.ideal ≤ P.cost * (lag k n + dist q.1 T.ask.1)
  lip : ∀ q ∈ T.patch P.cost, ∀ q' ∈ T.patch P.cost,
    dist (P.answer n q).1 (P.answer n q').1 ≤ P.cost * dist q q'
  yaw (s : Slot) : ∀ q ∈ T.patch P.cost, |s.get (P.answer n q).2| ≤ fee k (index l n s)
  yawLip (s : Slot) : ∀ q ∈ T.patch P.cost, ∀ q' ∈ T.patch P.cost,
    dist (s.get (P.answer n q).2) (s.get (P.answer n q').2) ≤
      fee k (index l n s) * (P.cost * dist q q')

/-- Guarantees at a fixed test: procedure for high depths including
numerical solution capability. -/
structure Solution (k : Knobs) (l : ℕ) (P : Proc D) : Prop where
  cost : 1 ≤ P.cost
  bound : ‖T.ideal‖ ≤ P.cost
  works : ∀ᶠ n in atTop, T.Works k l P n
  runs {ι : Type} {C : Ctx ι} {n : ι → ℕ} {q : ι → Ask D.d} :
    Runs .nc C n → C.Poly n → Tendsto n C.l atTop →
    RunsR .nc C q → (∀ᶠ i in C.l, q i ∈ T.patch P.cost) →
    RunsR .nc C (fun i => P.answer (n i) (q i))

/-! ### Hypotheses needed on this test -/

/-- Patch hypothesis on one access. -/
structure PortOK (k : Knobs) (t : TerminalSite D) (a : Access D.d) : Prop where
  solid : t.PatchSpec a k
  depth : ∃ C : ℝ, ∀ᶠ n in atTop, t.τ n ∈ Set.Icc (lag k n) (C * lag k n)

def testRead (x : Seek D.d) :=
  augmented (T.flip .near) (T.flip .far) x.2 (T.orbits x.1).1 (T.orbits x.1).2

/-- Uses just the equation and full regularity of `HyperPair`, plus patch specs. -/
structure Ready (k : Knobs) : Prop where
  port (s : Slot) : PortOK k (T.site s) (T.acc s)
  eqn : T.testRead T.seek = ((T.speeds, 0), 0)
  full : Regular T.testRead T.seek

end Test
end OAI.MathematicalPhysics.NewtonianGravity.One.Match

/-!
## Angular part of pair matching

Specification of geographic frame constructions needed in §§R,ZB.
We use second axis for seed pole in space. Two coordinate systems:
common and half axes; `U` rotates the former into the latter. The
half frame shows tiny ray variations from first axis. Momentum vectors
are expressed in **common** axes.

The scalar placeholder roll shift can be the test-variable twist in
the plane, with projected momenta zero.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match.Gauge

open Two.Final.Match Geographic NC Filter
open scoped RealInnerProductSpace Topology FastNormed FastBox FastCoord FastMatch

variable {d : ℕ}

/-- Reflections. -/
abbrev Flags := Slot → Bool

/-- Ray tilts in half axes, pole first component there at far end in space. -/
abbrev Thin (d : ℕ) := Both (V d) × ℝ

abbrev Axes (d : ℕ) := V d →L[ℝ] V d

/-- Both spin ratios, far roll in half axes, U. -/
abbrev Bulk (d : ℕ) := Both ℝ × ℝ × Axes d

/-- From pair solve: both relative shapes (raw) and twist. -/
abbrev Detail (d : ℕ) := Both (Center d) × ℝ

/-- Full data. -/
abbrev Kit (d : ℕ) := Thin d × Bulk d × Detail d

/-- Returned data:

* near roll minus far roll;
* projected binary angular momentum (circular units, space);
* pole, longitude (raw) at each end. -/
abbrev Decor (d : ℕ) := (ℝ × V d) × Both (Biv d × ℝ)

def Kit.tilt (x : Kit d) (s : Slot) := s.get x.1.1
def Kit.axial (x : Kit d) := x.1.2
def Kit.ratio (x : Kit d) (s : Slot) := s.get x.2.1.1
def Kit.φ (x : Kit d) := x.2.1.2.1
def Kit.U (x : Kit d) := x.2.1.2.2
def Kit.shape (x : Kit d) (s : Slot) := s.get x.2.2.1
def Kit.twist (x : Kit d) := x.2.2.2

def Decor.shift (y : Decor d) := y.1.1
def Decor.G (y : Decor d) := y.1.2
def Decor.pole (y : Decor d) (s : Slot) := (s.get y.2).1
def Decor.yaw (y : Decor d) (s : Slot) := (s.get y.2).2

/-- Ideal layout at positive spin ratios `b` and target amplitude q. -/
def seed (d : ℕ) (b : Both ℝ) (q : ℝ) : Kit d :=
  (0, (b, 0, 1), both (fun _ => aim d (0, q)), 0)

structure Ops (d : ℕ) where
  /-- Express pseudovector as vector (space). -/
  proj : Biv d →L[ℝ] V d
  /-- Get pole in common axes given U, roll and axial in half axes. -/
  pose : Axes d × ℝ × ℝ → Biv d
  /-- Roll of given pole (common). -/
  roll : Biv d → ℝ
  /-- Required near ray in far geographic frame, far area (space). -/
  need : Thin d × Bulk d → V d × ℝ
  /-- Finish readings. -/
  decor : Flags → Kit d → Decor d

/-- Coupling answer equations in this notation. -/
structure Pairing (g : Ops d) (i : Flags) (x : Kit d) : Prop where
  carry :
    Test.carry (g.need (x.1, x.2.1)).1 x.twist (reflect d (i .near) (x.shape .near)) =
      reflect d (i .far) (x.shape .far)
  area :
    axial (i .far) x.twist (0, x.shape .far) = (g.need (x.1, x.2.1)).2

/-- Exact readings and momentum relations given pair match and ray data. -/
structure Read (g : Ops d) (i : Flags) (x : Kit d) (δ : ℝ) (y : Decor d)
    (R : Slot → V d) : Prop where
  far : y.pole .far = g.pose (x.U, x.φ, x.axial)
  axial : d = 3 → ⟪x.U (g.proj (y.pole .far)), axis d 0⟫ = x.axial
  near : y.pole .near = g.pose (x.U, x.φ + y.shift, ⟪x.U (g.proj (y.pole .near)), axis d 0⟫)
  momentum (s : Slot) : ⟪y.G - x.ratio s • g.proj (y.pole s), R s⟫ = 0
  hit (t : Slot → Tip d) : (∀ s, (t s).orbit.2 = x.shape s) →
    (∀ s, (t s).pole = y.pole s) → (∀ s, (t s).yaw = y.yaw s) →
    (∀ s, Hit δ (t s) (parity (i s)) (x.ratio s) (t s).orbit.1 (R s)) ∧
      ((t .near).rays (parity (i .near)) (x.ratio .near)).2 =
        ((t .far).rays (parity (i .far)) (x.ratio .far)).2

structure WorksNear (g : Ops d) (i : Flags) (b : Both ℝ) (q : ℝ) : Prop where
  need : NCAt g.need (0, b, 0, 1)
  need_vertical : ∀ᶠ w in 𝓝 (b, 0, 1), g.need (0, w) = (axis d 0, 0)
  decor : NCAt (g.decor i) (seed d b q)
  shift_vertical : ∀ᶠ z in 𝓝 (seed d b q).2, (g.decor i (0, z)).shift = z.2.2
  momentum : d = 3 → (g.decor i (seed d b q)).G = q • axis d 1
  reads : ∀ᶠ z in 𝓝 (seed d b q) ×ˢ 𝓝 0,
    Pairing g i z.1 → IsRot z.1.U → ∀ R : Slot → V d, (∀ s, ‖R s‖ = 1) →
      (∀ s, z.1.U (R s) = axis d 0 + z.1.tilt s) →
      Read g i z.1 z.2 (g.decor i z.1) R

structure Valid (g : Ops d) : Prop where
  proj : NCConst g.proj
  proj_seed : d = 3 → g.proj (poleSeed d) = axis d 1
  pose : NCAt g.pose (1, 0, 0)
  pose_seed : g.pose (1, 0, 0) = poleSeed d
  pose_plane : d = 2 → ∀ x, g.pose x = poleSeed d
  roll : NCAt g.roll (poleSeed d)
  roll_eq : d = 3 → ∀ᶠ z in 𝓝 (0, 0), g.roll (g.pose (1, z)) = z.1
  recover : ∀ᶠ x in 𝓝 (1, 0, 0), IsRot x.1 →
    g.pose (1, g.roll (g.pose x), ⟪g.proj (g.pose x), axis d 0⟫) = g.pose x
  works (i : Flags) {b : Both ℝ} {q : ℝ} :
    (∀ s : Slot, 0 < s.get b) → 0 < q → q < 1/1000 → WorksNear g i b q

end OAI.MathematicalPhysics.NewtonianGravity.One.Match.Gauge
