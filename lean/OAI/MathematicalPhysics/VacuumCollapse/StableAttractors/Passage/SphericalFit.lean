module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs

/-!
# Spherical profile input for ray geometry (V C5.5)

`s : Side` here is not a time! On each cylinder use the clock `−s.sign * t`
(i.e., reversing time on the cap side) and subtract `F` to get an outgoing
null coordinate. Use the same global potential on both cylinders, evaluated
at `−s.sign * y` with `y = Y(radius)`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

open Cyl

/-- Profile and outgoing coordinate offsets, including horizons `c` in y-coordinate. -/
structure Profile where
  V : ℝ → ℝ
  c : Side → ℝ
  Y : Side → ℝ → ℝ
  F : Side → ℝ → ℝ

namespace Profile
variable (a : Profile) (s : Side)

def pot (y : ℝ) := a.V (-s.sign * y)

def rate := -deriv (a.pot s) (a.c s) / 2

def outgoing (x : X 4) := -s.sign * x 0 - a.F s (rad x)

def y (x : X 4) := a.Y s (rad x)

def quad (x v : X 4) :=
  let du := fderiv ℝ (a.outgoing s) x v
  let dy := fderiv ℝ (a.y s) x v
  let dn := fderiv ℝ (fun z => ang (X.tail z)) x v
  len dn ^ 2 - a.pot s (a.y s x) * du ^ 2 - 2 * du * dy

def flat (x v : X 4) :=
  len (X.tail v + (s.sign * v 0) • X.tail x) ^ 2 - v 0 ^ 2

end Profile

/-- Conformal spherical model in fixed two-cylinder coordinates.
Used together with `Cyl.Good`; bounds needed only in specified regions. -/
structure SphericalFit (a : Profile) (g : Pair) : Prop where
  reg : ∀ y, CAt 2 a.V y
  horizon : ∀ s, a.pot s (a.c s) = 0
  span : a.c .inner + 1 < -a.c .outer
  neg : ∀ y ∈ Ioo (a.c .inner) (-a.c .outer), a.V y < 0
  dec : ∀ s y, y ≤ a.c s → deriv (a.pot s) y < 0
  curv : ∀ y ∈ Icc (a.c .inner) (a.c .inner + 1), -4 ≤ deriv (deriv a.V) y
  away : a.c .inner ≠ -1
  regY : ∀ s, ∀ r ∈ Ioc (0 : ℝ) 1, CAt 3 (a.Y s) r ∧ 0 < deriv (a.Y s) r
  regF : ∀ s, ∀ r ∈ Ioc (0 : ℝ) 1, CAt 3 (a.F s) r ∧ 0 < deriv (a.F s) r
  pos : ∀ s, a.Y s 0.25 = a.c s
  over : ∀ r ∈ Icc (0.5 : ℝ) 1, a.Y .inner r = -a.Y .outer (1.5 - r)
  metric : ∀ s x, rad x ∈ Ioc 0 1 →
    ∃ l > 0, ∀ v, (g s x).bil v v = l * a.quad s x v
  center : ∀ s, ∃ d : ℝ, (s = .inner → d = -1) ∧ ∃ ε > 0,
    (∀ r ∈ Ioo 0 ε, a.Y s r = d - 1 / r) ∧
    (∀ x, rad x < ε → ∃ l > 0, ∀ v, (g s x).bil v v = l * Profile.flat s x v)

/-- Continuity along parameter for winding selection (Swing). -/
structure ProfilePath (f : ℝ → Profile) : Prop where
  c : ∀ s, Continuous (fun t => (f t).c s)
  val : Continuous (fun z : ℝ × ℝ => (f z.1).V z.2)
  der : Continuous (fun z : ℝ × ℝ => deriv (f z.1).V z.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
