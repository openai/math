module

public import Mathlib.Algebra.Ring.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two-cylinder coordinate conventions (V B1)

The interior cylinder describes the collapsing region; the exterior
continues the description into the expanding region and to (and,
auxiliarily, through) the future similarity horizon.

Both charts use a time coordinate followed by three spatial coordinates
(`x : X 4`; `x 0` the time, `x.tail` the spatial tuple). The time
coordinates τ and t both increase toward the future, though in opposite
directions under echo translations. Across the overlap the two Euclidean
coordinate radii sum to 1.5, and `τ+t = r` is the *interior* radius.

Metrics and other fields are defined on the full coordinate space,
with conditions imposed where needed; `Good` in particular asks for
regularity at the points of the **closed** cylinders, in the ambient
sense of `CAt`, and a temporal metric there (also on a neighborhood).
Totality doesn't amount to global geometric extension claims!
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

/-- The two coordinate charts of V B1.1. -/
inductive Side where
  | inner
  | outer
  deriving DecidableEq, Inhabited

def Side.other : Side → Side
  | .inner => .outer
  | .outer => .inner

/-- Closed! -/
def ball (R : ℝ) : Set (X 3) := {x | len x ≤ R}

/-- Ordinary spatial coordinate radius, same formula in both charts. -/
def rad (x : X 4) := len (X.tail x)

/-- Cylinder of spatial radius `R`. -/
def tube (R : ℝ) : Set (X 4) := {x | rad x ≤ R}

/-- Closed overlap (same set of coordinates in both charts). -/
def over : Set (X 4) := {x | 0.5 ≤ rad x ∧ rad x ≤ 1}

/-- Interior radius coordinate on the overlap. -/
def r : Side → X 4 → ℝ
  | .inner, x => rad x
  | .outer, x => 1.5 - rad x

/-- Coordinate transition FROM side s; as transition, for `rad ∈ (0, 1.5)`. -/
def cross (s : Side) (x : X 4) : X 4 :=
  X.cons (r s x - x 0) (((1.5 - rad x) / rad x) • X.tail x)

/-- V log scale: `-τ` on interior, `t-r` on exterior through `r ≤ 1.05`,
`t` for `r ≥ 1.15`. -/
def ell : Side → X 4 → ℝ
  | .inner, x => -x 0
  | .outer, x => x 0 - Real.smoothTransition ((1.15 - r .outer x) * 10) * r .outer x

/-- Translate both charts by one echo; `L` positive for shrinking. -/
def echo : Side → ℝ → X 4 → X 4
  | .inner, L, x => x + X.cons L 0
  | .outer, L, x => x + X.cons (-L) 0

/-- Total coordinate metric field on one cylinder. -/
abbrev GField := X 4 → Mat 4

/-- Total two-cylinder metric field. -/
abbrev Pair := Side → GField

/-- Time periodicity (also on extensions). -/
def Periodic {E : Type*} (f : X 4 → E) (L : ℝ) :=
  Function.Periodic f (X.cons L 0)

/-- Criterion for a good coordinate point of a spacetime metric. -/
abbrev GoodAt (k : ℕ∞) (g : GField) (x : X 4) := TemporalAt k g x

/-- The other clock differential temporal (used on slightly enlarged overlap). -/
def SwitchTime (g : GField) (s : Side) (x : X 4) :=
  IsTime (g x) dtCov (jac (cross s) x 0)

/-- Two-chart spacetime metric. We keep temporal margin through `r≥.45`
in interior; in particular all overlap radial levels are spacelike. -/
structure Good (k : ℕ∞) (g : Pair) : Prop where
  good : ∀ s, ∀ x ∈ tube 1, GoodAt k (g s) x
  agree : ∀ x ∈ over, g .inner x = pullMetric (cross .inner) (g .outer) x
  both : ∀ x ∈ tube 1, 0.45 ≤ rad x → SwitchTime (g .inner) .inner x

/-- Log length scale, used to restore the physical metric. -/
abbrev LogField := Side → X 4 → ℝ

/-- Flexible scale with (for k positive) echo-periodic differential and rate `c > 0`:
lengths scale by `exp (-c*L)` for an echo-periodic rescaled metric.
For stations of [V] we normally specialize to `ell`, with rate one. -/
structure GoodScale (k : ℕ∞) (L c : ℝ) (l : LogField) : Prop where
  rate : 0 < c
  reg : ∀ s, COn k (l s) (tube 1)
  shift : ∀ s x, l s (echo s L x) = l s x - c * L
  agree : ∀ x ∈ over, l .inner x = l .outer (cross .inner x)

/-- Undo rescaling. -/
def phys (l : LogField) (g : Pair) : Pair :=
  fun s x => Real.exp (2 * l s x) • g s x

/-- Marked ray rates, stored as a vector: κ (positive for a redshift) the log
reciprocal frequency factor per time, b the two slow growth rates (**not** ratios),
ω the spin. -/
abbrev Rates := X 4

def Rates.κ (v : Rates) := v 0
def Rates.b (v : Rates) : X 2 := fun i => v i.castSucc.succ
def Rates.ω (v : Rates) := v 3

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
