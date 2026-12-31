module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Pose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow

/-!
# Crossing in pose space

This file is an interface for the **finite-dimensional** step of the
primary solve (reflecting proof; ADS §H, “Adjustment after quantization”).
It lets us tune the common translation for equatorial cancellation *at
the same time* as solving the chamber force and lock equations.

The input criterion only needs

* the chamber rows, analytic along short lines,
* estimates giving them as difference quotients of a scalar cost
  (main term, through a small power error),
* and the slope estimate, without derivatives.

`CrossingTheory` gives exact tuning with zero rows, and the needed
non-degeneracy at the tuned pose.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Mem

/-- Pair interaction at time gap and sum of signed radii, with
the angular averaging constant included. -/
def pair [Zoom] (t r : K) : K :=
  -K.log (t^2 + r^2) / 2 + t^2 / (t^2 + r^2) + (K.log 2 - 1)

variable [Request] [Design] [Book] [Block]

open Pose

/-- The equatorial value of the radial potential to leading order. -/
def level (p : Pose) : K :=
  ∑ e, p.energy e * pair (-p.T e.1) (beta e)

def width (p : Pose) (i : Chamber) : K :=
  let t := p.T i
  let r := R i
  let g := K.real book.g
  let v := ((2*t)^2 * r^2 * g + (r^2 - t^2)^2 / g) / (t^2 + r^2)^2
  K.sqrt v / K.real (book.ip i)

def kick (p : Pose) (i : Chamber) : K :=
  2 * K.real (book.m i) * (-p.T i)^3 / ((p.T i)^2 + R i ^ 2)^2

/-- The slope to leading order (normalization includes the belt
coordinate scale). -/
def belt (p : Pose) : K :=
  K.real (2 / Real.sqrt Real.pi / target) * ∑ i, kick p i / width p i

/-! ## Leading cost

The two chamber motions are time translation by `t` and dilation
about the chamber center by factor `a` (with L²-normalization).
`fee` records the bounded or very slowly growing correction to
the opposite-ruling self-cost. We needn't differentiate it.
-/

def pairCost (fee : Side → Side → K) (p : Pose)
    (a t : Chamber → K) (e e' : Side) : K :=
  let T' i := p.T i + t i
  let R' (w : Side) := a w.1 * beta w
  let i := e.1
  let j := e'.1
  (p.energy e / a i) * (p.energy e' / a j) *
    if i = j ∧ e ≠ e' then
      logPlume + fee e e' - K.log (a i)
    else
      pair (T' i - T' j) (R' e + R' e')

def selfCost (fee : Side → Side → K) (p : Pose) (a t : Chamber → K) : K :=
  (∑ e, ∑ e', pairCost fee p a t e e') / 2

/-- Quotients for the self cost; also include the contribution from
the compensating potential. -/
def leading (fee : Side → Side → K) (p : Pose) (d : K) : Pose :=
  let c := selfCost fee p
  (fun i => (c 1 (Pi.single i d) - c 1 0) / d,
   fun i => (c (1 + Pi.single i d) 0 - c 1 0) / d + mass i * level p)

/-! ## Tuning criterion -/

/-- Approximation of the force and lock rows. -/
def CostOK (fee : Side → Side → K) (p row : Pose) : Prop :=
  Price 0.15 (row - leading fee p (mon 0.25))

def FeeOK (fee : Side → Side → K) : Prop :=
  ∀ e e', |fee e e'| ≤ K.sqrt logPlume

structure Crossing (row : Pose → Pose) (slope : Pose → K) : Prop where
  approx : ∃ fee, FeeOK fee ∧ ∀ p : Pose, p.Valid → CostOK fee p (row p)
  price (p : Pose) : p.Valid → Price 0 (row p)
  beltway (p : Pose) :
    p.Valid → Shadows ((plume * slope p - belt p) / haze^2) 0
  lift_row : LiftsOn row {p | p.Valid}
  lift_slope : LiftsOn slope {p | p.Valid}
  sum (p : Pose) : p.Valid → ∑ i, (row p).1 i = 0
  arc {p : Pose} : ({s | High 0 (s-p)} ⊆ {s : Pose | s.Valid}) →
    ∀ v : Pose, Price 0.01 v → Arc (fun t => row (p + t • v))

/-- Full rank, using times with the first omitted (on both sides)
as well as all lock variables. -/
def bordered (row : Pose → Pose) (p v : Pose) : Pose :=
  let y := difZ row p v
  (Function.update y.1 0 (v.1 0), y.2)

structure Rank (row : Pose → Pose) (p : Pose) : Prop where
  surj : Function.Surjective (bordered row p)
  cost (q : ℝ) (v : Pose) : Price q (bordered row p v) → Price q v

structure Tuned (row : Pose → Pose) (slope : Pose → K) (p : Pose) : Prop where
  valid : p.Valid
  inside : ∀ s : Pose, High 0 (s - p) → s.Valid
  tune : slope p = K.sqrt plume
  zero : row p = 0
  lock (i : Chamber) : Shadows (p.b i) (book.lock i / (2 * book.m i))
  rank : Rank row p

class CrossingTheory : Prop where
  tune {row : Pose → Pose} {slope : Pose → K} :
    Crossing row slope → ∃ p, Tuned row slope p
  level_limit (p : Pose) : p.Valid →
    Shadows (level p) (book.factor * (book.level + book.total * (Real.log 2 - 1)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
