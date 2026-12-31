module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTBasic

/-!
# The early slab in a development

Use interior coordinates `y=(τ,x)` even to describe the part of the early
slab in the exterior cylinder, up to but excluding the future similarity
horizon. Here r (`rad y`) is the length of x. In the overlap and toward
the horizon, `t=r-τ` is exterior time, and the exterior radius is
`1.5-r`, with the same angle (`Cyl.cross`).

`EarlySlab` remembers the metric on both cylinders (including their
auxiliary parts) for comparing with models. In the statements it's
specified by a scaled launch, so:

* The horizon has exterior radius close to .25. In particular, we
  don't need the exterior center to represent this region.
* The physical metrics agree across the overlap. Moreover, both
  clocks are temporal throughout `.45 ≤ r ≤ 1`, so one may regard
  the overlap as extended to this range.

Thus one may read e.g. `τ ≥ 0`, `t ≤ .459` as the bounds of the full
slab as in the manuscript (faces meeting within this extended overlap).
Our embedded region is strictly pre-horizon, imposed with `τ ≥ 0`,
`t < .46`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl

/-- Metric pair and horizon specifying the early slab. -/
structure EarlySlab where
  /-- Physical (including any constant scale). -/
  pair : Cyl.Pair
  /-- Horizon graph: exterior radius, as function of exterior time and angle. -/
  horizon : X 4 → ℝ

namespace EarlySlab

def t (y : X 4) : ℝ := rad y - y 0

/-- Time orientation, specified pointwise by temporal covectors.
Either choice works in the overlap. -/
def orient (y : X 4) : X 4 :=
  if rad y ≤ 0.75 then dtCov else jac (cross .inner) y 0

variable (E : EarlySlab)

/-- r of the horizon. -/
def cap (t : ℝ) (θ : X 3) := 1.5 - E.horizon (X.cons t θ)

/-- Gap to horizon; set to 1 at the center. -/
def gap (y : X 4) : ℝ :=
  if 0 < rad y then E.cap (t y) (ang (X.tail y)) - rad y else 1

/-- Physical metric in the single-chart description. -/
def g (y : X 4) : Mat 4 :=
  if rad y ≤ 0.75 then E.pair .inner y
  else pullMetric (cross .inner) (E.pair .outer) y

/-- Physical early slab strictly before horizon. Boundary: initial face at τ=0. -/
def domain : Set (X 4) :=
  {y | 0 ≤ y 0 ∧ t y < 0.46 ∧ 0 < E.gap y}

abbrev pre : ST := ST.coord E.domain E.g orient

end EarlySlab

/-- A collapse region in spacetime S. See `Embedded`. -/
structure CollapsePatch (S : ST) where
  early : EarlySlab
  place : X 4 → S

namespace CollapsePatch

open Filter Topology

variable {S : ST} (P : CollapsePatch S)

abbrev domain : Set (X 4) := P.early.domain

def region : Set S := P.place '' P.domain

/-- The patch places the strictly pre-horizon slab isometrically in S,
with its initial face corresponding to the base. -/
structure Embedded (base : Set S) : Prop where
  regular : P.early.pre.Regular 40
  isoEmb : P.early.pre.IsoEmb S P.place
  initial : ∀ y ∈ P.domain, P.place y ∈ base ↔ y 0 = 0

/-- Event in the inner core (r≤.45) at clock τ.
These coordinates are automatically in `P.domain` in the statements. -/
def Located (p : S) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∃ x : X 3, len x ≤ 0.45 ∧ P.place (X.cons τ x) = p

/-- Approaching a horizon point within this patch, one cannot accumulate
in S. -/
def FutureBoundary : Prop :=
  ∀ x : X 4, 0 ≤ x 0 → EarlySlab.t x < 0.46 → P.early.gap x = 0 →
  ∀ p ∈ S.pts, ∃ U ∈ 𝓝 p, ∀ᶠ y in 𝓝[P.domain] x, P.place y ∉ U

end CollapsePatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
