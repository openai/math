module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.District
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Front

/-!
# Geometry of an installed flight tube (Passage, Kit.2)

The design is chosen before installation and persists; qualitative tests
are required up to closures of the open cones, to give ordinary margins by
compactness. The design includes numerical constants used for period choice.
One point that may move with the station is the exact short printing shot.

Three roles for unit launch directions in this region:

* guide (corridor) rays; includes a special cone used for short flights,
  e.g. the detector rays;
* ruling rays, for which we require detailed aiming data through outer
  horizon crossing;
* the printing cone, which is separated from these two. The print is
  a short shot from the site hitting the focus worldline.

The flight data `Tube` and placement `Print` are output interfaces of
the construction (see `TubeAPI`); not to be confused with conditions
such as `Escape` used en route to these conclusions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

open Cyl Ray Wedge

/-- Parameters to choose for the flight design, including the district
(region with corridors and rulings). -/
structure Design where
  district : Transmit.District
  time : ℝ
  /-- Center of short regular/exit/probe cone. -/
  fan : X 3
  /-- Center of printing cone. -/
  ink : X 3
  gateRadius : ℝ
  /-- Short time scale. -/
  τ : ℝ
  /-- Buffer for horizon crossings, in radial gap. -/
  δ : ℝ
  B : ℝ
  /-- Upper bound on source proximity. -/
  near : ℝ
  deriving Inhabited

namespace Design

variable (d : Design)

def site := d.district.event d.time

def Cone (c : X 4 → Set (X 3)) (x : X 4) (p : X 3) :=
  (x, p) ∈ closure {z : X 4 × X 3 | z.1 ∈ d.district.region ∧ z.2 ∈ c z.1}

abbrev Guide := d.Cone d.district.corridor
abbrev Rule := d.Cone d.district.rulings

def Admits (x : X 4) (p : X 3) : Prop := d.Guide x p ∨ d.Rule x p

end Design

/-- Placement of printing shot at a station. -/
structure Print (g : GField) (Z : Zoom) (d : Design) (p : X 3) (w : ℝ) : Prop where
  unit : len p = 1
  cone : dist p d.ink ≤ d.gateRadius / 2
  short : w ∈ Ioc d.time (d.time + d.τ / 5)
  hit : event w (flow g 0 d.time w (X.tail d.site, p)) = Z.chart (X.cons w focus)

/-- Short-time local geometry, including front Jacobian and sky estimate,
for all directions. -/
structure Short (g : GField) (d : Design) : Prop where
  good : ∀ (u t : ℝ), |t - u| ≤ d.τ → ∀ z, len z.1 ≤ 0.4 → freq z = 1 →
    Segment g u t z (tube 1) ∧
    (Tune.frontD g u z t (Tune.frontSeed g u z)).det ≠ 0
  sky : ∀ (u t : ℝ), |t - u| ≤ d.τ → ∀ (x p q : X 3),
    len x ≤ 0.4 → len p = 1 → len q = 1 →
    |t - u| * dist p q ≤ d.B * dist (flow g 0 u t (x, p)).1 (flow g 0 u t (x, q)).1

/-- Interior angular label in the alignment chart. -/
def yLabel (Z : Zoom) (refTime u : ℝ) (z : Phase 3) : X 2 :=
  X.tail (Z.label refTime u z).1

def Near (Z : Zoom) (d : Design) (y : X 4) : Prop :=
  dist y (Z.chart (X.cons (y 0) focus)) < d.near

/-- Data for each admitted direction. Includes sign and proximity
bounds up through a buffer beyond the inner horizon (in gap). -/
structure Run (g : Pair) (H : Horizon) (Z : Zoom) (d : Design)
    (u : ℝ) (z : Phase 3) : Prop where
  basin : Z.Basin u z
  label : d.B⁻¹ ≤ ‖yLabel Z u u z‖
  rank : ∀ q, z.2 ⬝ᵥ q = 0 → fderiv ℝ (yLabel Z u u) z (0, q) = 0 → q = 0
  bounds : ∀ t ≤ endTime g u z,
    let w := flow (g .inner) 0 u t z
    let r := Z.sample u u z t
    d.B⁻¹ ≤ ‖r.1‖ ∧ ‖r.1‖ ≤ d.B ∧
    (depth Z.b u t ≤ d.B⁻¹ → d.B⁻¹ ≤ ‖X.tail r.1‖) ∧
    (gap H (event t w) ≤ d.δ →
      Near Z d (event t w) ∧ freq w ≤ d.B * (-w.2 0) ∧ r.2 0 < 0)
  past : ∀ t < u, Projects 2 (prop (g .inner) u t z vertPlane)

/-- Sky separation in the tail. -/
structure Separation (Z : Zoom) (d : Design) (u : ℝ) (x p q : X 3) : Prop where
  tail (t : ℝ) (ht : t ≤ u - d.τ) :
    dist p q ≤ d.B * dist (Z.sample u u (x, p) t).1 (Z.sample u u (x, q) t).1
  limit : dist p q ≤ d.B * dist (yLabel Z u u (x, p)) (yLabel Z u u (x, q))

/-- The gap buffer is cleared quickly. -/
def Brief (g : Pair) (H : Horizon) (d : Design) (u : ℝ) (z : Phase 3) : Prop :=
  ∀ t ≤ endTime g u z, gap H (event t (flow (g .inner) 0 u t z)) ≤ d.δ →
    t < u + d.τ / 4

def inkPos (Z : Zoom) (u : ℝ) (z : Phase 3) (t : ℝ) : X 3 :=
  X.tail (Z.unchart (event t (flow Z.g 0 u t z))) - focus

/-- Additional requirements on the printing cone: during a short flight,
always near the focus worldline, with strong monotonicity in coordinate 0
of the uncharted position's spatial part. -/
structure Ink (Z : Zoom) (d : Design) (u : ℝ) (z : Phase 3) : Prop where
  near : ∀ t, |t - u| ≤ d.τ → Near Z d (event t (flow Z.g 0 u t z))
  secant : ∀ s t, |s - u| ≤ d.τ → |t - u| ≤ d.τ → s ≤ t →
    let v := inkPos Z u z t - inkPos Z u z s
    t - s ≤ d.B * v 0 ∧ ‖X.tail v‖ ≤ d.B * v 0

/-- Sheet transversality at a horizon crossing, for ruling variations
following a corridor velocity at launch with angular label fixed. No
momentum normalization imposed on the variation. -/
def Transverse (g : Pair) (h : Side → Horizon) (Z : Zoom) (d : Design)
    (s : Side) (u t : ℝ) (z : Phase 3) : Prop :=
  let w := through g s u t z
  gap (h s) (event t w) = 0 →
  let v := (rhs (g s) 0 t w).1
  let hp := X.tail (normal s (h s) (event t w))
  let gen := (rhs (g s) 0 t (w.1, hp)).1
  ∀ p, len p = 1 → d.Guide (event u z) p →
    let b := (rhs (g .inner) 0 u (z.1, p)).1
    ∀ q, fderiv ℝ (fun a => yLabel Z u a.1 a.2) (u, z) (1, b, q) = 0 →
      ∀ c : ℝ, (fderiv ℝ (fun a => through g s a.1 t a.2) (u, z) (1, b, q)).1 ≠
        c • (gen - v)

/-- Closed interval admits a caustic-free optical patch. -/
def ClearLag (G : GField) (z : ℝ → Phase 3) (a b : ℝ) : Prop :=
  ∃ L, IsLag (z a) L ∧ ∀ t ∈ Icc a b, Projects 2 (prop G a t (z a) L)

/-- A ruling with aiming data; `stop` is a post-crossing time in exterior
coordinates. -/
structure Aimed (n : ℕ) (g : Pair) (h : Side → Horizon) (Z : Zoom) (d : Design)
    (u : ℝ) (z : Phase 3) (stop : ℝ) : Prop where
  after : birth g u z < stop
  gap : gapOut g h u z stop < -d.δ
  outer (t) (ht : t ∈ Icc (birth g u z) stop) :
    |t + u| ≤ d.B ∧ 0.2 < len (through g .outer u t z).1 ∧
    Projects 1 (relay g .outer u t z vertPlane) ∧
    (gapOut g h u z t ≤ 0 → Projects 2 (relay g .outer u t z vertPlane)) ∧
    Transverse g h Z d .outer u t z
  inner (t) (ht : t ≤ endTime g u z) :
    (t ≠ u → Projects 1 (prop (g .inner) u t z vertPlane)) ∧
    (t ≠ u → |t - u| ≤ d.τ → Projects 2 (prop (g .inner) u t z vertPlane)) ∧
    Transverse g h Z d .inner u t z
  innerPatches : ∀ a b, a ≤ b → b ≤ endTime g u z →
    Patches (ClearLag (g .inner) (fun t => through g .inner u t z)) (n + 1) a b
  outerPatches : ∀ a b, a ≤ b → birth g u z ≤ a → b ≤ stop →
    Patches (ClearLag (g .outer) (fun t => through g .outer u t z)) (n + 1) a b

/-- Flight geometry. Used together with a periodic district, a print shot
and a zoom on the interior metric (`Z.g = g .inner`). -/
structure Tube (n : ℕ) (g : Pair) (h : Side → Horizon) (Z : Zoom) (d : Design) : Prop where
  radius : 0 < d.gateRadius
  time : 0 < d.τ
  buffer : 0 < d.δ
  large : 2 ≤ d.B
  positive : 0 < d.near
  ok : d.district.Ok (g .inner)
  fan : len d.fan = 1
  ink : len d.ink = 1
  region : ∀ x ∈ closure d.district.region,
    rad x < 0.4 ∧ gap (h .inner) x < 0 ∧ Near Z d x
  site (x) (h : dist x d.site ≤ d.gateRadius) : x ∈ d.district.region
  short : Short (g .inner) d
  exits (u z) (h : event u z ∈ closure d.district.region) (hz : freq z = 1) :
    Exits g u z ∧ endTime g u z ≤ u + d.B
  run (u z) (hz : freq z = 1) (ha : d.Admits (event u z) z.2) :
    Run g (h .inner) Z d u z
  sep (u x p q) (hp : len p = 1) (hq : len q = 1)
      (ha : d.Admits (X.cons u x) p) (hb : d.Admits (X.cons u x) q) :
    Separation Z d u x p q
  aim (u z) (hz : freq z = 1) (hr : d.Rule (event u z) z.2) :
    (¬ d.Guide (event u z) z.2) ∧ Brief g (h .inner) d u z ∧
    ∃ stop, Aimed n g h Z d u z stop
  fanCone (u z) (hz : freq z = 1) (hx : dist (event u z) d.site ≤ d.gateRadius)
      (hp : dist z.2 d.fan ≤ d.gateRadius) :
    z.2 ∈ d.district.corridor (event u z) ∧ Brief g (h .inner) d u z
  /-- Comoving spatial block for detector rays. -/
  spatial (u z) (hz : freq z = 1) (hx : dist (event u z) d.site ≤ d.gateRadius)
      (hp : dist z.2 d.fan ≤ d.gateRadius) (t) (ht : t ≤ endTime g u z)
      (hb : gap (h .inner) (event t (flow (g .inner) 0 u t z)) ≤ d.δ) :
    let q := Z.read u u z
    ∀ v, ‖v‖ ≤ d.B * ‖fderiv ℝ
      (fun x => (Z.sample u u (Z.emit u u (x, q.2)) t).1) q.1 v‖
  inkCone (u z) (hz : freq z = 1) (hx : dist (event u z) d.site ≤ d.gateRadius)
      (hp : dist z.2 d.ink ≤ d.gateRadius) :
    (¬ d.Admits (event u z) z.2) ∧ Brief g (h .inner) d u z ∧ Ink Z d u z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
