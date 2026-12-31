module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw

/-!
# Making a stave wing: strip shots

See ADS breact (optical patches; strips), bchirp (chirp geometry),
rgeo (families of rays). This file is on the **input** side of a procedure,
called the lens, which makes a WKB pen wing.
See `B.Stave.Core` and `B.Stave.Law` for vocabulary and the output laws.

A `Shot` gives the spacetime positions of a congruence and also of
patch rays with a nearby displacement parameter. It could have been
made e.g. by null geodesic flow from a launch section. Here we don't
presume a spacetime symmetry, or that the departure positions agree
for displaced rays.

Primarily we're interested in **tiled** wings, but this works for untiled
also. As compared to full tiles in ADS we use a single strip coordinate;
it can have unwrapped period jumps. Ink is a margin for computations,
larger than light, ensuring the data apply to ruling segments.
The reliability condition is `Shot.Quality`. It uses fees finer than
the final width: we need particular prices for screen conditioning,
torque calibration, and the ratio of leaf and congruence determinants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL Stave Wing Ultra ZoomCalc
open scoped Matrix

/-- Input to the lens, one snapshot; also the type of raw input. -/
structure Shot (A : Type) where
  g : (Fin 4 → A) → Matrix (Fin 4) (Fin 4) A
  /-- Tile wavelength; used also as a rendering scale. -/
  tau : A
  /-- Port length to use when tiled. -/
  port : A
  /-- Congruence chart. -/
  chart : Chart A
  /-- Ink area, pressuring estimates even where there's no light. -/
  ink : Coord A → A
  /-- Strip coordinate; the tile phase in turns is `tile/tau`. -/
  tile : Launch A → A
  shine : Launch A → A
  canvas : Coord A → A
  hinge : Coord A → A
  /-- Positive guard (affine coordinates). -/
  plus : Coord A → A
  minus : Coord A → A
  knit : Launch A → Launch A
  fine : Launch A → A
  q : Launch A → Matrix (Fin 2) (Fin 2) A
  p : Launch A → Matrix (Fin 2) (Fin 2) A
  /-- Phase; first argument is displacement, in tile-coordinate units. -/
  u : A → Launch A → A
  /-- Patch position with the same displacement argument. -/
  hit : A → Coord A → Fin 4 → A

namespace Shot

def theta {A : Type} [Field A] (f : Shot A) (l : Launch A) : A :=
  f.tile l / f.tau

variable [Zoom]

/-- Filled calculation point (bright ink). -/
def Filled (f : Shot K) (a : Coord K) : Prop :=
  Bright (f.ink a)

/-- Compatibility with raw input. `h` is the calculation width;
we only have to represent the displaced position on the filled part,
and don't have to represent it or the displaced phase beyond the relevant
displacement widths. -/
structure Renders (h : ℝ) (f : Shot K) (F : Hy (Shot ℝ)) : Prop where
  g : Models f.g F.g
  tau : Reads f.tau F.tau
  port : Reads f.port F.port
  chart : f.chart.Renders F.chart
  ink : Models f.ink F.ink
  tile : Models f.tile F.tile
  shine : Models f.shine F.shine
  canvas : Models f.canvas F.canvas
  hinge : Models f.hinge F.hinge
  plus : Models f.plus F.plus
  minus : Models f.minus F.minus
  knit : Models f.knit F.knit
  fine : Models f.fine F.fine
  q : Models f.q F.q
  p : Models f.p F.p
  u : ModelsOn (Function.uncurry f.u) (Function.uncurry F.u) {x | High h x.1}
  hit : ModelsOn (Function.uncurry f.hit) (Function.uncurry F.hit)
    {x | High h x.1 ∧ f.Filled x.2}

/-! ## Leaf geometry in displaced coordinates -/

section
variable (f : Shot K)

/-- Direction keeping the strip index (tile minus displacement) fixed. -/
def leaf (a : Coord K) (i : Fin 4) : K × Coord K :=
  (difZ f.tile a.1 (unit i).1, unit i)

/-- Core position Jacobian. -/
def core (a : Coord K) : M4 :=
  Matrix.of fun i j => difZ f.chart.pos a (unit j) i

/-- Leaf position Jacobian. -/
def jac (μ : K) (a : Coord K) : M4 :=
  Matrix.of fun i j => difZ (Function.uncurry f.hit) (μ, a) (f.leaf a j) i

def opt (μ : K) (a : Coord K) : K4 :=
  fun j => difZ (fun z : K × Coord K => f.u z.1 z.2.1) (μ, a) (f.leaf a j)

def adapt (μ : K) (a : Coord K) : M4 :=
  Matrix.of fun i j => if i = 0 then f.opt μ a j else if i = j then 1 else 0

def frame (μ : K) (a : Coord K) : M4 :=
  f.jac μ a * (f.adapt μ a)⁻¹

/-- Screen metric in Rosen coordinates. -/
def screen (μ : K) (a : Coord K) : M2 :=
  ((f.frame μ a)ᵀ * f.g (f.hit μ a) * f.frame μ a).submatrix ys ys

/-- Jacobian ratio at zero displacement. -/
def ratio (a : Coord K) : K :=
  (f.jac 0 a).det / (f.core a).det

/-- Test the nominal metric against a leaf ruling.
This condition can come, for example, from shooting null geodesics
from the correct launch jet. -/
def Dual (μ : K) (a : Coord K) : Prop :=
  ∀ i, ((f.jac μ a)ᵀ * f.g (f.hit μ a) * f.jac μ a) 3 i = -f.opt μ a i

/-! ### Quantities for calibration -/

/-- Derivative of the Legendre-coordinate field `g`, in affine coordinates. -/
def charge (a : Coord K) : K :=
  pair (f.screen 0 a)⁻¹ (f.q a.1) / 2

/-- Slope. -/
def tilt (a : Coord K) : K :=
  pair (f.screen 0 a)⁻¹ (f.p a.1) / pair (f.screen 0 a)⁻¹ (f.q a.1)

/-- Slope per unit affine time. -/
def rate (a : Coord K) : K :=
  difZ f.tilt a (0, 1)

/-- Derivative of Legendre-coordinate field with respect to slope. -/
def gain (a : Coord K) : K :=
  f.charge a / f.rate a

def mesh (l : Launch K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => difZ f.knit l (Pi.single j 1) i

end

/-! ## Criteria -/

/-- Range and aperture signals, including the ink margin to the launch time. -/
structure Aperture (h : ℝ) (f : Shot K) : Prop where
  ink (a) : f.ink a ∈ Set.Icc 0 1
  stretch (a) {s} : s ∈ Set.uIcc 0 a.2 → f.ink a ≤ f.ink (a.1, s)
  extend {a} : 0 < f.chart.light a → f.ink a = 1
  extent {a} : f.Filled a → Price (-h) a.2

  shine (l) : f.shine l ∈ Set.Icc 0 1
  canvas (a) : f.canvas a ∈ Set.Icc 0 1
  hinge (a) : f.hinge a ∈ Set.Icc 0 1
  light {a} : 0 < f.canvas a → f.chart.light a = 1

  between (l) {s t v : K} : s ≤ t → t ≤ v →
    min (f.canvas (l, s)) (f.canvas (l, v)) ≤ f.canvas (l, t)
  switch {l} : 0 < f.shine l →
    ∃ s t, f.canvas (l, s) = 1 ∧ f.canvas (l, t) = 1 ∧ f.hinge (l, s) = 0 ∧ f.hinge (l, t) = 1
  mono {l} : 0 < f.shine l → Monotone (fun s => f.hinge (l, s))

  plus (a) : f.plus a ∈ Set.Icc 0 1
  minus (a) : f.minus a ∈ Set.Icc 0 1
  antitone (l) : Antitone (fun s => f.plus (l, s))
  monotone (l) : Monotone (fun s => f.minus (l, s))
  guard_plus {a} : Bright (f.chart.light a) → 0 < f.shine a.1 → f.hinge a ≠ 1 → f.plus a = 1
  guard_minus {a} : Bright (f.chart.light a) → 0 < f.shine a.1 → f.hinge a ≠ 0 → f.minus a = 1

/-- Duplicate lifts, including any phase jumps.
The displaced ray germs have to agree through the ink margin,
even at core coordinates outside the light. The germ test at each
such point asks nothing about uniformity of neighborhoods. -/
structure Deck (r : Gear) (f : Shot K) (a b : Coord K) : Prop where
  shift {d} : Bright (f.chart.light a) → High r.b d → f.chart.Same (a+d) (b+d)
  ink (s) : f.ink (a.1, s) = f.ink (b.1, s)
  shine : f.shine a.1 = f.shine b.1
  canvas : f.canvas a = f.canvas b
  hinge : f.hinge a = f.hinge b
  plus (s) : f.plus (a.1, s) = f.plus (b.1, s)
  minus (s) : f.minus (a.1, s) = f.minus (b.1, s)
  q : f.q a.1 = f.q b.1
  p : f.p a.1 = f.p b.1
  theta : IntK (f.theta a.1 - f.theta b.1)
  knit (i) : IntK (f.knit a.1 i - f.knit b.1 i)
  mask : IntK ((r.ratio * f.u 0 a.1 + f.fine a.1) - (r.ratio * f.u 0 b.1 + f.fine b.1))

  knit_shift {d} : High r.b d →
    f.knit (a.1+d) - f.knit a.1 = f.knit (b.1+d) - f.knit b.1
  fine_shift {d} : High r.b d →
    f.fine (a.1+d) - f.fine a.1 = f.fine (b.1+d) - f.fine b.1
  tile : ∀ᶠ d in nhdsZ 0,
    f.tile (a.1+d) - f.tile a.1 = f.tile (b.1+d) - f.tile b.1
  u : ∀ᶠ d : K × Launch K in nhdsZ 0,
    f.u d.1 (a.1+d.2) - f.u 0 a.1 = f.u d.1 (b.1+d.2) - f.u 0 b.1
  hit {s} : f.Filled (a.1, s) → ∀ᶠ d : K × Coord K in nhdsZ 0,
    f.hit d.1 ((a.1, s)+d.2) = f.hit d.1 ((b.1, s)+d.2)

/-- The mesh test is as in the wing law. -/
structure Mesh (r : Gear) (f : Shot K) (l : Launch K) : Prop where
  price : Price (-r.stitch - r.b) (f.mesh l)
  det_low : Low (r.b - 3 * r.stitch) (f.mesh l).det
  inv : Price (r.stitch - r.b) (f.mesh l)⁻¹
  knit {d} : High r.b d → f.knit (l+d) = f.knit l + (f.mesh l).mulVec d

/-- Geometry and torque tests on a central ruling.

The ratio condition ensures strip registration will be well conditioned,
and inside the port the tile reading will be in the desired half-period.
We allow large displacement distortion away from the port by slowly
returning from the peak. The ratio margin is literal, not just a price,
and can hold even when the port has price zero. -/
structure Center (h : ℝ) (r : Gear) (f : Shot K) (a : Coord K) : Prop where
  zero : f.hit 0 a = f.chart.pos a
  core_low : Low h (f.core a).det
  opt_low : Low h (f.opt 0 a 0)
  ratio_lower : 10 ^ 6 * f.port ≤ f.ratio a
  ratio_upper : 10 ^ 6 * f.port * f.ratio a ≤ 1

  det_pos : 0 < (f.screen 0 a).det
  diagonal : 0 < f.screen 0 a 0 0
  screen : Price (-min r.η h) (f.screen 0 a)
  screen_inv : Price (-min r.η h) (f.screen 0 a)⁻¹

  q : Price (-h) (f.q a.1)
  p : Price (-h) (f.p a.1)
  q_symm : (f.q a.1).IsSymm
  p_symm : (f.p a.1).IsSymm
  charge_pos : 0 < f.charge a
  charge_low : Low h (f.charge a)
  tilt : Bright (f.chart.light a) → f.tilt a ∈ Set.Icc (-1) 1
  rate_pos : 0 < f.rate a
  rate_low : Low h (f.rate a)
  gain : Price 0 (f.gain a)
  gain_low : Low r.cost (f.gain a)

/-- Conditions on displaced positions. The dual test need only
hold as a germ: this will allow deriving it by a propagation law
for displacements sufficiently close to zero without a price
threshold in that argument. -/
structure Patch (h : ℝ) (f : Shot K) (a : Coord K) : Prop where
  dual : ∀ᶠ μ in nhdsZ 0, f.Dual μ a
  g {μ} : High h μ → Price (-h) (f.g (f.hit μ a))
  symm {μ} : High h μ → (f.g (f.hit μ a)).IsSymm

/-- Plain: we still specify `tau`, and an internal `port` needn't be
the gear's port; the displacement argument is dummy. -/
structure Plain (h : ℝ) (f : Shot K) : Prop where
  tile : f.tile = 0
  u {μ} : High h μ → f.u μ = f.u 0
  hit {a μ} : f.Filled a → High h μ → f.hit μ a = f.hit 0 a

/-- Snapshot part of the criterion. -/
structure Meets (h : ℝ) (r : Gear) (f : Shot K) : Prop where
  tau_pos : 0 < f.tau
  tau : ExactPrice r.pitch f.tau
  port_pos : 0 < f.port
  port_small : f.port ≤ 1 / 10 ^ 6
  port_low : Low (min h (r.offset / 100)) f.port
  port : r.tiled = true → f.port = r.port
  aperture : f.Aperture h
  deck {a b} : f.chart.Same a b → f.Deck r a b
  mesh {a} : Bright (f.chart.light a) → f.Mesh r a.1
  center {a} : f.Filled a → f.Center h r a
  patch {a} : f.Filled a → f.Patch h a
  plain : r.tiled = false → f.Plain h

variable {ρ : Type}
local notation "V" => (ρ → K)

/-- Rates for joint derivatives of some fields that needn't be bounded. -/
structure Rates (h : ℝ) (r : Gear) (f : V → Shot K) (v : V) (a : Coord K) : Prop where
  knit : Bright ((f v).chart.light a) → ∀ {d}, Price 0 d →
    Price (-r.stitch - r.b)
      (difZ (fun x : V × Launch K => (f x.1).knit x.2) (v, a.1) d)
  fine : Bright ((f v).chart.light a) → ∀ {d}, Price 0 d →
    Price (-r.b) (difZ (fun x : V × Launch K => (f x.1).fine x.2) (v, a.1) d)
  tile {d} : Price 0 d →
    Price (-h) (difZ (fun x : V × Launch K => (f x.1).tile x.2) (v, a.1) d)
  hit {μ d} : High h μ → Price 0 d →
    Price (-h) (difZ (fun x : K × V × Coord K => (f x.2.1).hit x.1 x.2.2) (μ, v, a) d)
  u {μ d} : High h μ → Price 0 d →
    Price (-h) (difZ (fun x : K × V × Launch K => (f x.2.1).u x.1 x.2.2) (μ, v, a.1) d)

/-- Input criterion, for a family over the spectator variable. The bulk
of the shot computations are with fields on the ink corridor; in
particular for the metric, only its evaluation at (displaced) hits has
a width requirement here.

The wide gap `room` lets internal geometry estimates spend generously,
while `port_low` is a separate budget to preserve joint analyticity
even after the degree-one map of strip offsets is inverted. -/
structure Quality (h : ℝ) (r : Gear) (f : V → Shot K) : Prop where
  valid : r.Valid
  nonneg : 0 ≤ h
  room : 10 ^ 50 * h ≤ r.b
  tau (v w) : (f v).tau = (f w).tau
  port (v w) : (f v).port = (f w).port
  meets (v) : (f v).Meets h r
  chart : Chart.Quality r.b r.b (fun v => (f v).chart)
  shine : UniformZ r.b (fun x : V × Launch K => (f x.1).shine x.2)
  canvas : UniformZ r.b (fun x : V × Coord K => (f x.1).canvas x.2)
  hinge : UniformZ r.b (fun x : V × Coord K => (f x.1).hinge x.2)
  knit : UniformZ r.b (fun x : V × Launch K => (f x.1).knit x.2)
  fine : UniformZ r.b (fun x : V × Launch K => (f x.1).fine x.2)

  plus : UniformZ h (fun x : V × Coord K => (f x.1).plus x.2)
  minus : UniformZ h (fun x : V × Coord K => (f x.1).minus x.2)
  q : UniformZ h (fun x : V × Launch K => (f x.1).q x.2)
  p : UniformZ h (fun x : V × Launch K => (f x.1).p x.2)
  ink : UniformZ h (fun x : V × Coord K => (f x.1).ink x.2)
  tile : UniformZ h (fun x : V × Launch K => (f x.1).tile x.2)

  lifts_g : Lifts (fun x : V × K4 => (f x.1).g x.2)
  lifts_hit : LiftsOn (fun x : K × V × Coord K => (f x.2.1).hit x.1 x.2.2)
    {x | High h x.1 ∧ (f x.2.1).Filled x.2.2}
  lifts_u : LiftsOn (fun x : K × V × Launch K => (f x.2.1).u x.1 x.2.2)
    {x | High h x.1}

  hol_g {v a} : (f v).Filled a →
    Hol (fun x : K × V × Coord K => (f x.2.1).g ((f x.2.1).hit x.1 x.2.2)) (disc h (0, v, a))
  hol_hit {v a} : (f v).Filled a →
    Hol (fun x : K × V × Coord K => (f x.2.1).hit x.1 x.2.2) (disc h (0, v, a))
  hol_u (v l) :
    Hol (fun x : K × V × Launch K => (f x.2.1).u x.1 x.2.2) (disc h (0, v, l))
  rates {v a} : (f v).Filled a → Rates h r f v a

/-- Quality in one snapshot. -/
abbrev Solo (h : ℝ) (r : Gear) (f : Shot K) : Prop :=
  Quality h r (fun _ : Empty → K => f)

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
