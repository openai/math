module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Gentle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere

/-!
# Areal gauge and rays

Interface to the geometry of the spherical family, especially
for [V] C6.

In the region through the second horizon we have coordinates
(s,y,n), with exp(-s) the areal radius, y the radial coordinate
as in C5 and n the unit angle (away from the center). The metric,
up to a factor exp(-2s):

    2q ds² + 2(1-2p) ds dy - 2a dy² + |dn|².

Since `a>0` and `a q = p(1-p)` the radial block has determinant -1,
a timelike y-direction, and a regular null frame:

    N₊=(-a,p), N₋=(1,b),    b=(1-p)/a.

We also have these coordinates globally except the centers (but
not necessarily the same metric formula in the cap beyond the second
horizon).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false

open Set

/-- Profiles and change to punctured coordinates. The horizons lie
at y=c,d and the launch plane is y=h. -/
structure Polar where
  q : ℝ → ℝ
  p : ℝ → ℝ
  a : ℝ → ℝ
  T : ℝ → ℝ
  R : ℝ → ℝ
  c : ℝ
  d : ℝ
  h : ℝ

namespace Polar

variable (P : Polar)

def b (y : ℝ) := (1 - P.p y) / P.a y

def slope (y : ℝ) := P.T y / P.R y
def delta (y : ℝ) := P.R y * deriv P.T y - P.T y * deriv P.R y

/-- The coordinate map. -/
def event (s y : ℝ) (n : X 3) : X 4 :=
  Real.exp (-s) • X.cons (P.T y) (P.R y • n)

def yCoord (x : X 4) : ℝ :=
  Function.invFun P.slope (x 0 / len x.tail)

def sCoord (x : X 4) : ℝ :=
  Real.log (P.R (P.yCoord x) / len x.tail)

/-- Scaled coordinate basis action, derivative multiplied by exp(s). -/
def vec (y : ℝ) (n : X 3) (ds dy : ℝ) (dn : X 3) : X 4 :=
  X.cons (-P.T y * ds + deriv P.T y * dy)
    ((-P.R y * ds + deriv P.R y * dy) • n + P.R y • dn)

/-- Metric product of vectors under vec. -/
def form (y ds dy : ℝ) (dn : X 3) (es ey : ℝ) (en : X 3) :=
  2 * P.q y * ds * es + (1 - 2 * P.p y) * (ds * ey + dy * es) -
  2 * P.a y * dy * ey + dn ⬝ᵥ en

/-- Time component of N₊ (vector via `vec`). -/
def outTime (y : ℝ) := P.T y * P.a y + deriv P.T y * P.p y

/-- Time component of N₋. -/
def inTime (y : ℝ) := -P.T y + deriv P.T y * P.b y

/-! ## Properties supplied -/

open Filter MeasureTheory
open scoped Topology

/-- Global properties of the profiles. -/
structure Shape (P : Polar) (reg : ℕ) : Prop where
  reg_q : ContDiff ℝ reg P.q
  reg_p : ContDiff ℝ reg P.p
  reg_a : ContDiff ℝ reg P.a
  reg_b : ContDiff ℝ reg P.b
  reg_T : ContDiff ℝ reg P.T
  reg_R : ContDiff ℝ reg P.R

  pb (y) : P.p y * P.b y = P.q y
  ab (y) : P.a y * P.b y = 1 - P.p y
  a_pos (y) : 0 < P.a y
  p_pos {y} : 0 < P.p y ↔ y < P.d
  p_zero {y} : P.p y = 0 ↔ y = P.d
  b_pos {y} : 0 < P.b y ↔ P.c < y
  b_zero {y} : P.b y = 0 ↔ y = P.c
  deriv_q_pos {y} (hy : y ≤ P.c) : 0 < deriv P.q y

  c_lt : P.c < P.h
  lt_d : P.h < P.d
  T_zero : P.T P.h = 0
  R_pos (y) : 0 < P.R y
  delta_pos (y) : 0 < P.delta y
  outTime_pos (y) : 0 < P.outTime y
  inTime_pos (y) : 0 < P.inTime y
  flat : ∀ᶠ y in atBot, P.q y = -y * (y+2)/2 ∧
    P.p y = -y/2 ∧ P.a y = 1/2 ∧ P.T y = y+1 ∧ P.R y = 1
  far : ∀ᶠ y in atTop, P.T y = y-1 ∧ P.R y = 1

/-- We have a chart covering the punctured space except for both centers. -/
structure Chart (P : Polar) (reg : ℕ) : Prop where
  slope_strict : StrictMono P.slope
  y_reg {x : X 4} (hx : x.tail ≠ 0) : CAt reg P.yCoord x
  s_reg {x : X 4} (hx : x.tail ≠ 0) : CAt reg P.sCoord x
  coords_event (s y) {n : X 3} (hn : len n = 1) :
    P.sCoord (P.event s y n) = s ∧
    P.yCoord (P.event s y n) = y ∧
    ang (P.event s y n).tail = n ∧
    (P.event s y n).tail ≠ 0
  event_coords {x : X 4} (hx : x.tail ≠ 0) :
    P.event (P.sCoord x) (P.yCoord x) (ang x.tail) = x
  event_fderiv (s y n ds dy dn) :
    fderiv ℝ (fun t : ℝ × ℝ × X 3 => P.event t.1 t.2.1 t.2.2) (s, y, n) (ds, dy, dn)
      = Real.exp (-s) • P.vec y n ds dy dn
  near_center {x : X 4} (hx : x 0 < 0) (hc : x.tail = 0) :
    Tendsto P.yCoord (𝓝[{u : X 4 | u.tail ≠ 0}] x) atBot
  near_far {x : X 4} (hx : 0 < x 0) (hc : x.tail = 0) :
    Tendsto P.yCoord (𝓝[{u : X 4 | u.tail ≠ 0}] x) atTop

/-- Metric formula through the second horizon. -/
structure Physics (P : Polar) (g : Met) : Prop where
  metric (s) {y n} (hy : y ≤ P.d) (hn : len n = 1)
      (ds dy dn es ey en) (hdn : n ⬝ᵥ dn = 0) (hen : n ⬝ᵥ en = 0) :
    (g (P.event s y n)).bil (P.vec y n ds dy dn) (P.vec y n es ey en)
      = P.form y ds dy dn es ey en
  center_flat {x : X 4} (hx : x 0 < 0) (hc : x.tail = 0) :
    ∀ᶠ u in 𝓝 x, g u = mink 3

open Red

def dy (g : Met) (z : RayPt) :=
  fderiv ℝ P.yCoord z.1 (rayField g z).1

/-- Ray geometry including strict turns before the first horizon,
and a gap from zero for positive y-speeds of lit rays approaching that
horizon. -/
structure Motion (P : Polar) (g : Met) (bright : Br) : Prop where
  center {x : X 4} (hx : x 0 < 0) (hc : x.tail = 0) :
    ∀ᶠ u in 𝓝 x, bright u = 0
  turn (z : RayPt) (hx : z.1.tail ≠ 0) (hp : z.2 ≠ 0)
      (hy : P.yCoord z.1 < P.c) (hd : P.dy g z = 0) :
    0 < fderiv ℝ (P.dy g) z (rayField g z)
  exterior (z : RayPt) (hx : z.1.tail ≠ 0) (hp : z.2 ≠ 0)
      (hy : P.yCoord z.1 ∈ Icc P.c P.d) :
    0 < P.dy g z ∨
      P.dy g z = 0 ∧ (P.yCoord z.1 = P.c ∨ P.yCoord z.1 = P.d) ∧
        bright z.1 z.2 = 0
  gap : ∃ ε > (0 : ℝ), ∀ z : RayPt, z.1.tail ≠ 0 → z.2 ≠ 0 →
    P.yCoord z.1 ∈ Icc (P.c - ε) P.c → bright z.1 z.2 ≠ 0 →
    0 ≤ P.dy g z → ε ≤ P.dy g z

end Polar

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
