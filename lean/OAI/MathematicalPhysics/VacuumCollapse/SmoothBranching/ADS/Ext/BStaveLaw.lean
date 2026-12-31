module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# Legality for geometry of one pen

See `Stave.Core` for terminology and references to ADS.

We give laws to support use in WKB; they are formulated over the zoom field.
The main conditions:

* `Stave.Quality r g s` for gear `r`, nominal metric `g`, stave `s`. We
  include a spectator variable `v`: Rosen etc. equations use a snapshot (one
  value of `v`), while regularity is joint.
* `Mast.Quality`: between the wings and the larger sail there is room for
  an envelope to carry tile oscillations. This is certified by a mast. We
  will be able to take larger or smaller envelopes for different uses.

These focus on diagrams, equations, prices, widths. Further conditions in
this file:

* `Stave.Stocked`: which geometry factors need to be available in the
  coefficient algebra;
* `Stave.Against`: interaction with earlier kernels.

It's essential that one can
legitimize a stave multiple ways depending on its context.

## Margins

The main reliability condition is **bright** light (positive with standard
margin). For deck consistency it will be convenient to specify persistence
of changes of lift under certain small shifts. This helps with viewing some
expressions as if through an atlas with translations as chart transitions
(e.g., involving a sample at a nearby mesh point).

Many bounds on the data are just *value* bounds, often needed only on the
bright part and with offset in the portal. Bounds on derivatives can usually
be recovered if working in a slightly smaller portal and with the necessary
width losses. For unbounded fields such as unwrapped phases there's also
a first derivative condition.

We reserve `r.offset` for the width consumed in working with strip offset:
in particular this goes with **joint** analyticity on boxes. A price
`-r.offset` allows some distortion when translating this offset to a tile
phase, and is used for the reciprocal of the port length.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open DSL ZoomCalc

variable [Zoom]

namespace Stave
open Wing

/-- Foundational requirements on gear. Applications may want stronger
separations. -/
structure Gear.Valid (r : Gear) : Prop where
  η_nonneg : 0 ≤ r.η
  cost_nonneg : 0 ≤ r.cost
  offset_nonneg : 0 ≤ r.offset
  cap_nonneg : 0 ≤ r.cap
  η_le : r.η ≤ r.b
  cost_le : r.cost ≤ r.b
  offset_le : r.offset ≤ r.b
  cap_le : r.cap ≤ r.b
  lt_pitch : 10 ^ 6 * r.b < r.pitch
  lt_stitch : 10 ^ 6 * r.pitch < r.stitch
  port_pos : 0 < r.port
  port_le : r.port ≤ 1 / 10
  port_low : Low r.offset r.port

/-- Requirements on the nominal metric in one snapshot. -/
structure Nominal (r : Gear) (g : K4 → M4) : Prop where
  symm (x) : (g x).IsSymm
  det_neg (x) : (g x).det < 0
  det_low (x) : Low r.b (g x).det
  price (x) : Price (-r.b) (g x)
  inv_price (x) : Price (-r.b) (g x)⁻¹

end Stave

open Stave

namespace Wing

/-! ## Parts of the wing laws -/

variable (r : Gear)

/-- We hold slots open by aperture signals, rather than functions
giving ends of intervals. Convex superlevels on the canvas then
maintain the whole stretch needed in a switch construction. -/
structure Aperture (f : Wing K) : Prop where
  shine (l) : f.shine l ∈ Set.Icc 0 1
  canvas (a) : f.canvas a ∈ Set.Icc 0 1
  hinge (a) : f.hinge a ∈ Set.Icc 0 1

  light {a} : 0 < f.canvas a → f.chart.light a = 1
  extent {a} : Bright (f.chart.light a) → Price (-r.b) a.2
  slope {a} : Bright (f.chart.light a) → f.warp.slope a ∈ Set.Icc (-1) 1

  between (l) {s t v : K} : s ≤ t → t ≤ v →
    min (f.canvas (l, s)) (f.canvas (l, v)) ≤ f.canvas (l, t)
  switch {l} : 0 < f.shine l →
    ∃ s t, f.canvas (l, s) = 1 ∧ f.canvas (l, t) = 1 ∧ f.hinge (l, s) = 0 ∧ f.hinge (l, t) = 1
  mono {l} : 0 < f.shine l → Monotone (fun s => f.hinge (l, s))
  guard_plus {a} : Bright (f.chart.light a) → 0 < f.shine a.1 → f.hinge a ≠ 1 →
    f.warp.plus (f.warp.bend a) = 1
  guard_minus {a} : Bright (f.chart.light a) → 0 < f.shine a.1 → f.hinge a ≠ 0 →
    f.warp.minus (f.warp.bend a) = 1

/-- The central diagram: patch and core coordinates. -/
structure Diagram (f : Wing K) : Prop where
  enter_zero (a) : f.enter 0 a = a
  leave_enter (z a) : f.leave z (f.enter z a) = a
  enter_leave (z a) : f.enter z (f.leave z a) = a
  skew (z a) : Price (r.pitch - r.b) (f.skew z a)
  unskew (z a) : Price (r.pitch - r.b) (f.unskew z a)

  drift {a} : Bright (f.chart.light a) →
    ∀ z, f.drift z a = f.theta a.1 - f.theta (f.leave z a).1
  send_zero (a) : f.send 0 a = 0
  recv_send (z a) : f.recv (f.send z a) a = z
  send_recv (z a) : f.send (f.recv z a) a = z
  mono (a) : StrictMono (fun z => f.send z a)
  send_sec (z v a) : Price (-r.offset) ((f.send z a - f.send v a) / (z - v))
  recv_sec (z v a) : Price (-r.offset) ((f.recv z a - f.recv v a) / (z - v))
  send_port {a} : Bright (f.chart.light a) → f.send r.port a ≤ 1 / 4

/-- Offset periodicity concerns all integer shifts in the zoom field.
The changes for `send` and `recv` themselves are degree one. -/
structure Periods (f : Wing K) : Prop where
  skew : PeriodicZ f.skew
  unskew : PeriodicZ f.unskew
  drift : PeriodicZ f.drift
  undrift : PeriodicZ f.undrift
  u : PeriodicZ f.u
  w : PeriodicZ f.w
  pol : PeriodicZ f.pol

/-- Untiled case. -/
structure Plain (f : Wing K) : Prop where
  theta : f.theta = 0
  skew : f.skew = 0
  unskew : f.unskew = 0
  drift : f.drift = 0
  undrift : f.undrift = 0
  u (z) : f.u z = f.u 0
  w (z) : f.w z = f.w 0
  pol (z) : f.pol z = f.pol 0

/-- Deck conditions at a pair of duplicate lifts.

The `u` difference between lifts is allowed to be an arbitrary
constant, but the rounded mask has integer jump. For the chirp signature
we ask agreement on each whole slope line, even though agreement with
some of the physical fields will be used just on small intervals. -/
structure Deck (f : Wing K) (a c : Coord K) : Prop where
  shift {h} : High r.b h → f.chart.Same (a + h) (c + h)

  g (y) : f.warp.g (a.1, y) = f.warp.g (c.1, y)
  leg (y) : f.leg (a.1, y) = f.leg (c.1, y)
  shine : f.shine a.1 = f.shine c.1
  canvas : f.canvas a = f.canvas c
  hinge : f.hinge a = f.hinge c
  skew (z) : f.skew z a = f.skew z c
  unskew (z) : f.unskew z a = f.unskew z c
  drift (z) : f.drift z a = f.drift z c
  undrift (z) : f.undrift z a = f.undrift z c
  q : f.q a.1 = f.q c.1
  p : f.p a.1 = f.p c.1
  w (z) : f.w z a = f.w z c
  pol (z) : f.pol z a = f.pol z c

  theta : IntK (f.theta a.1 - f.theta c.1)
  knit (i) : IntK (f.knit a.1 i - f.knit c.1 i)
  mask (z) : IntK (f.mask r.ratio z a.1 - f.mask r.ratio z c.1)

  theta_shift {h} : High r.b h →
    f.theta (a.1 + h) - f.theta a.1 = f.theta (c.1 + h) - f.theta c.1
  knit_shift {h} : High r.b h →
    f.knit (a.1 + h) - f.knit a.1 = f.knit (c.1 + h) - f.knit c.1
  fine_shift {h} : High r.b h →
    f.fine (a.1 + h) - f.fine a.1 = f.fine (c.1 + h) - f.fine c.1
  u_shift {h} : High r.b h →
    ∀ z, f.u z (a.1 + h) - f.u 0 a.1 = f.u z (c.1 + h) - f.u 0 c.1

/-- Pose equations and bounds. These include small offset variation
of the prepared data and the primitive `w`. The v-column of the Jacobi
geometry (if obtained by varying strip offset) may contribute
substantially even at zero offset: this is a statement comparing
**leaf** geometry. -/
structure Pose (g : K4 → M4) (f : Wing K) (z : K) (a : Coord K) : Prop where
  jac : Price (-r.b) (f.jac z a)
  jac_low : Low r.b (f.jac z a).det
  jac_small : Price (r.pitch - r.b) (f.jac z a - f.jac 0 a)
  opt : Price (-r.b) (f.opt z a)
  opt_low : Low r.b (f.opt z a 0)
  opt_small : Price (r.pitch - r.b) (f.opt z a - f.opt 0 a)

  rosen (i) : f.metric g 0 z a 3 i = if i = 0 then -1 else 0

  screen : Price (-r.η) (f.screen g 0 z a)
  screen_inv : Price (-r.η) (f.screen g 0 z a)⁻¹
  orthonormal : (f.pol z a).transpose * f.screen g 0 z a * f.pol z a = 1

  w_symm : (f.w z a).IsSymm
  w : Price (-r.b) (f.w z a)
  w_small : Price (r.pitch - r.b) (f.w z a - f.w 0 a)
  dif_w : difZ (f.w z) a (0, 1) = (1 / 2 : K) • (f.screen g 0 z a)⁻¹
  pol : Price (-r.b) (f.pol z a)
  pol_small : Price (r.pitch - r.b) (f.pol z a - f.pol 0 a)
  dif_pol : difZ (f.pol z) a (0, 1) =
    let G := f.screen g 0 z
    (-1 / 2 : K) • ((G a)⁻¹ * difZ G a (0, 1) * f.pol z a)

/-- Entrywise contraction on two-by-two matrices. -/
def pair (m n : M2) : K := ∑ i, ∑ j, m i j * n i j

/-- Calibration at offset zero:
`w:q` is a good coordinate; `w:p` gives a strictly convex function
of it with derivative the slope. The primitives have the right
constants, not just derivatives. -/
structure Calibration (g : K4 → M4) (f : Wing K) (a : Coord K) : Prop where
  q : Price (-r.b) (f.q a.1)
  p : Price (-r.b) (f.p a.1)
  q_symm : (f.q a.1).IsSymm
  p_symm : (f.p a.1).IsSymm
  q_pos : 0 < pair (f.screen g 0 0 a)⁻¹ (f.q a.1)
  q_low : Low r.b (pair (f.screen g 0 0 a)⁻¹ (f.q a.1))
  wq : pair (f.w 0 a) (f.q a.1) = f.warp.g (f.warp.bend a)
  wp : pair (f.w 0 a) (f.p a.1) =
    f.warp.slope a * f.warp.g (f.warp.bend a) - f.leg (f.warp.bend a)

/-- Local affine structure of mesh. -/
structure Mesh (f : Wing K) (l : Launch K) : Prop where
  mesh : Price (-r.stitch - r.b) (f.mesh l)
  det_low : Low (r.b - 3 * r.stitch) (f.mesh l).det
  inv : Price (r.stitch - r.b) (f.mesh l)⁻¹
  knit {h} : High r.b h → f.knit (l + h) = f.knit l + (f.mesh l).mulVec h

/-- Structural laws of a wing in one snapshot. -/
structure Legal (g : K4 → M4) (f : Wing K) : Prop where
  chart : f.chart.Legal
  warp : f.warp.Legal f.chart
  g_price (l) {y} : Price 0 y → Price (-r.b) (f.warp.g (l, y))
  leg_price (l) {y} : Price 0 y → Price (-r.b) (f.leg (l, y))
  dif_leg (a) : difZ f.leg a (0, 1) = f.warp.g a

  aperture : f.Aperture r
  diagram : f.Diagram r
  periods : f.Periods
  plain : r.tiled = false → f.Plain

  deck {a c} : Bright (f.chart.light a) → f.chart.Same a c → f.Deck r a c
  pose {z a} : z ∈ r.portal → Bright (f.chart.light a) → f.Pose r g z a
  calibration {a} : Bright (f.chart.light a) → f.Calibration r g a
  mesh {a} : Bright (f.chart.light a) → f.Mesh r a.1
  dif_offset {a} : Bright (f.chart.light a) →
    ∀ z, Price (r.pitch - r.b) (difZ (fun t => f.u t a.1) z 1)

end Wing

open Wing

namespace Sail

/-- The square of the tile covector, with the inverse nominal metric. -/
def symbol (g : K4 → M4) (s : Sail K) (x : K4) : K :=
  dotProduct (s.freq x) ((g x)⁻¹.mulVec (s.freq x))

structure Legal (r : Gear) (g : K4 → M4) (s : Sail K) : Prop where
  flag (x) : s.flag x ∈ Set.Icc 0 1
  freq {x} : Bright (s.flag x) → Price (-r.pitch - r.b) (s.freq x)
  symbol_pos {x} : Bright (s.flag x) → 0 < s.symbol g x
  symbol_low {x} : Bright (s.flag x) → Low (r.b - 2 * r.pitch) (s.symbol g x)
  untiled : r.tiled = false → s.flag = 0 ∧ s.freq = 0

end Sail

namespace Stave

/-- Stave laws in one snapshot. -/
structure Legal (r : Gear) (g : K4 → M4) (s : Stave K) : Prop where
  valid : r.Valid
  nominal : Nominal r g
  tiled : s.tiled = r.tiled
  port : s.port = r.port
  wing (e) : (s.wing e).Legal r g
  sail : s.sail.Legal r g
  disjoint {x} : r.tiled = false →
    Bright ((s.wing false).chart.pad x) → ¬ Bright ((s.wing true).chart.pad x)

end Stave

namespace Mast

/-- Realization of tile characters on a substantial part of the
mast. We ask for a local phase; it's not part of the data. These laws
will imply multiplicativity, unit modulus and the equations of
differentiated characters. -/
def LocalPhase (r : Gear) (s : Stave K) (m : Mast) (x : K4) : Prop :=
  ∃ q : K4 → K, Hol q (disc r.b x) ∧ ∀ y ∈ disc r.b x,
    (∀ h, difZ q y h = dotProduct (s.sail.freq y) h) ∧
    ∀ k, r.Freq k → m.tile k y = KC.wave (k * q y)

/-- Mast laws in one snapshot. -/
structure Legal (r : Gear) (s : Stave K) (m : Mast) : Prop where
  mark (x) : m.mark x ∈ Set.Icc 0 1
  flag {x} : Bright (m.mark x) → s.sail.flag x = 1
  phase {x} : Bright (m.mark x) → m.LocalPhase r s x
  pad (e) {x} : r.tiled = true → Bright ((s.wing e).chart.pad x) → m.mark x = 1
  tile (e) {a k} : r.tiled = true → Bright ((s.wing e).chart.light a) → r.Freq k →
    m.tile k ((s.wing e).chart.pos a) = KC.wave (k * sign e * (s.wing e).theta a.1)
  untiled : r.tiled = false → m.mark = 0

end Mast

/-! ## Quality, including joint regularity -/

namespace Wing

/-- Strip fields (those with an offset argument). -/
structure Strip {X A R S : Type} [Reps X R] [Reps A S]
    [Sub X] [Prices X] [Arcs X] [Arcs A] (r : Gear) (f : K × X → A) : Prop where
  lifts : Lifts f
  hol (z x) : Hol f (disc r.offset z ×ˢ disc r.b x)

variable {ρ : Type}
local notation "V" => (ρ → K)

/-- Bounds on joint derivatives of unbounded fields. -/
structure Rates (r : Gear) (f : V → Wing K) (v : V) (l : Launch K) : Prop where
  theta {h} : Price 0 h →
    Price (-r.pitch - r.b) (difZ (fun x : V × Launch K => (f x.1).theta x.2) (v, l) h)
  knit {h} : Price 0 h →
    Price (-r.stitch - r.b) (difZ (fun x : V × Launch K => (f x.1).knit x.2) (v, l) h)
  fine {h} : Price 0 h →
    Price (-r.b) (difZ (fun x : V × Launch K => (f x.1).fine x.2) (v, l) h)
  u (z) {h} : Price 0 h →
    Price (-r.b) (difZ (fun x : K × V × Launch K => (f x.2.1).u x.1 x.2.2) (z, v, l) h)

/-- Wing regularity. Used along with `Legal` at each spectator. -/
structure Quality (r : Gear) (f : V → Wing K) : Prop where
  /-- We don't require sharp chart conditioning (`η`) here, just the fee `b`.
  It may be more natural to use a different parametrization on the
  ruling when sharp conditioning is needed. -/
  chart : Chart.Quality r.b r.b (fun v => (f v).chart)
  warp : Warp.Quality r.b r.cost (fun v => (f v).chart) (fun v => (f v).warp)
  rates {v a} : Bright ((f v).chart.light a) → Rates r f v a.1

  leg : UniformZ r.b (fun x : V × Coord K => (f x.1).leg x.2)
  theta : UniformZ r.b (fun x : V × Launch K => (f x.1).theta x.2)
  shine : UniformZ r.b (fun x : V × Launch K => (f x.1).shine x.2)
  canvas : UniformZ r.b (fun x : V × Coord K => (f x.1).canvas x.2)
  hinge : UniformZ r.b (fun x : V × Coord K => (f x.1).hinge x.2)
  knit : UniformZ r.b (fun x : V × Launch K => (f x.1).knit x.2)
  fine : UniformZ r.b (fun x : V × Launch K => (f x.1).fine x.2)
  q : UniformZ r.b (fun x : V × Launch K => (f x.1).q x.2)
  p : UniformZ r.b (fun x : V × Launch K => (f x.1).p x.2)

  skew : Strip r (fun x : K × V × Coord K => (f x.2.1).skew x.1 x.2.2)
  unskew : Strip r (fun x : K × V × Coord K => (f x.2.1).unskew x.1 x.2.2)
  drift : Strip r (fun x : K × V × Coord K => (f x.2.1).drift x.1 x.2.2)
  undrift : Strip r (fun x : K × V × Coord K => (f x.2.1).undrift x.1 x.2.2)
  u : Strip r (fun x : K × V × Launch K => (f x.2.1).u x.1 x.2.2)
  w : Strip r (fun x : K × V × Coord K => (f x.2.1).w x.1 x.2.2)
  pol : Strip r (fun x : K × V × Coord K => (f x.2.1).pol x.1 x.2.2)

end Wing

/-- Quality of a family of staves. -/
structure Stave.Quality {ρ : Type} (r : Gear) (g : (ρ → K) → K4 → M4)
    (s : (ρ → K) → Stave K) : Prop where
  legal (v) : (s v).Legal r (g v)
  nominal : UniformZ r.b (Function.uncurry g)
  nominal_inv : UniformZ r.b (fun z : (ρ → K) × K4 => (g z.1 z.2)⁻¹)
  wing (e) : Wing.Quality r (fun v => (s v).wing e)
  flag : UniformZ r.b (fun z : (ρ → K) × K4 => (s z.1).sail.flag z.2)
  freq : UniformZ r.b (fun z : (ρ → K) × K4 => (s z.1).sail.freq z.2)

/-- Quality of a mast family. The width of `tile k` includes the
actual tile oscillation cost. Only a joint function of spectator and
spacetime at **fixed** harmonic `k`; we don't ask for lifting also
in `k`. -/
structure Mast.Quality {ρ : Type} (r : Gear) (s : (ρ → K) → Stave K)
    (m : (ρ → K) → Mast) : Prop where
  legal (v) : (m v).Legal r (s v)
  mark : UniformZ r.b (fun z : (ρ → K) × K4 => (m z.1).mark z.2)
  tile {k} : r.Freq k →
    UniformZ (r.pitch + 4 * r.b + r.cap) (fun z : (ρ → K) × K4 => (m z.1).tile k z.2)

/-! ## Geometry factors

Here is a further list, asking that geometry factors be available in the
designated coefficient class `A`. It's separated from price and regularity
requirements; in applications it may be important that the class is chosen
to carry yet more information. Here `β` is arbitrary (index of scenarios).
Offsets used as parameters of probes are fixed across the family.

* For fields given on a chart we use the criterion `Chart.Admits`, allowing
  us to restrict to where the data will actually be used. We can interpret
  this as admission after multiplying by any light marker and viewing the
  field on spacetime.
* Here and below, some variables have a `Band` condition to be able to
  deploy e.g. smooth cutoffs (using Fourier).
* We give some explicit redundancy (e.g., list the screen metric).
* Chart and warp have further such demands not included here: we only list
  factors specific to the pen.
-/

variable {β ρ : Type}
local notation "V" => (ρ → K)
local notation "Coeff" => (β → V × K4 → KC) → Prop

namespace Wing

/-- Quarter power of screen determinant. -/
def quarter (G : M2) : K := K.sqrt (K.sqrt G.det)

variable (A : (β → (ρ → K) × K4 → KC) → Prop)

/-- Admission condition on this wing. -/
abbrev Admits (f : β → V → Wing K) :=
  Chart.Admits (fun b v => (f b v).chart) A

/-- Factors used with offset in the portal. -/
structure PoseStock (g : β → V → K4 → M4) (f : β → V → Wing K) (z : K) : Prop where
  w (i j) : Admits A f (fun b x => (f b x.1).w z x.2 i j)
  pol (i j) : Admits A f (fun b x => (f b x.1).pol z x.2 i j)
  jac (i j) : Admits A f (fun b x => (f b x.1).jac z x.2 i j)
  jac_inv (i j) : Admits A f (fun b x => ((f b x.1).jac z x.2)⁻¹ i j)
  opt (i) : Admits A f (fun b x => (f b x.1).opt z x.2 i)
  opt_inv : Admits A f (fun b x => (((f b x.1).opt z x.2 0)⁻¹ : K))
  frame (i j) : Admits A f (fun b x => (f b x.1).frame 0 z x.2 i j)
  frame_inv (i j) : Admits A f (fun b x => ((f b x.1).frame 0 z x.2)⁻¹ i j)
  screen (i j) : Admits A f (fun b x => (f b x.1).screen (g b x.1) 0 z x.2 i j)
  screen_inv (i j) : Admits A f (fun b x => ((f b x.1).screen (g b x.1) 0 z x.2)⁻¹ i j)
  area : Admits A f (fun b x => quarter ((f b x.1).screen (g b x.1) 0 z x.2))
  area_inv : Admits A f (fun b x => ((quarter ((f b x.1).screen (g b x.1) 0 z x.2))⁻¹ : K))
  cq : Admits A f (fun b x =>
    let G := (f b x.1).screen (g b x.1) 0 z x.2
    ((pair G⁻¹ ((f b x.1).q x.2.1))⁻¹ : K))
  quad (t : Fin 2 → K) : Admits A f (fun b x =>
    let G := (f b x.1).screen (g b x.1) 0 z x.2
    ((dotProduct t (G⁻¹.mulVec t))⁻¹ : K))

/-- Geometry factors for a wing. No unwrapped phase values are
required. -/
structure Stocked (r : Gear) (g : β → V → K4 → M4) (f : β → V → Wing K) : Prop where
  leg : Admits A f (fun b x => (f b x.1).leg ((f b x.1).warp.bend x.2))
  shine : Band 0 (Admits A f) (fun b x => (f b x.1).shine x.2.1)
  canvas : Band 0 (Admits A f) (fun b x => (f b x.1).canvas x.2)
  hinge : Admits A f (fun b x => (f b x.1).hinge x.2)
  q (i j) : Admits A f (fun b x => (f b x.1).q x.2.1 i j)
  p (i j) : Admits A f (fun b x => (f b x.1).p x.2.1 i j)

  theta (h) : Admits A f (fun b x => (difZ (f b x.1).theta x.2.1 h : K))
  mesh (i j) : Admits A f (fun b x => (f b x.1).mesh x.2.1 i j)
  mesh_inv (i j) : Admits A f (fun b x => ((f b x.1).mesh x.2.1)⁻¹ i j)
  fine (h) : Admits A f (fun b x => (difZ (f b x.1).fine x.2.1 h : K))
  u (z h) : Admits A f (fun b x => (difZ (Function.uncurry (f b x.1).u) (z, x.2.1) h : K))

  skew_fst (z i) : Admits A f (fun b x => ((f b x.1).skew z x.2).1 i)
  skew_snd (z) : Admits A f (fun b x => ((f b x.1).skew z x.2).2)
  unskew_fst (z i) : Admits A f (fun b x => ((f b x.1).unskew z x.2).1 i)
  unskew_snd (z) : Admits A f (fun b x => ((f b x.1).unskew z x.2).2)
  drift (z) : Band r.cap (Admits A f) (fun b x => (f b x.1).drift z x.2)
  pose {z} : z ∈ r.portal → PoseStock A g f z

end Wing

namespace Stave

/-- Nominal metric volume factor. -/
def volume (M : M4) : K := K.sqrt (-M.det)

/-- Geometry factors for a stave on its own. Does not specify those
of the chart or warp; see above. -/
structure Stocked (A : Coeff) (r : Gear) (g : β → V → K4 → M4)
    (s : β → V → Stave K) (m : β → V → Mast) : Prop where
  nominal (i j) : A (fun b x => g b x.1 x.2 i j)
  nominal_inv (i j) : A (fun b x => (g b x.1 x.2)⁻¹ i j)
  vol : A (fun b x => volume (g b x.1 x.2))
  vol_inv : A (fun b x => ((volume (g b x.1 x.2))⁻¹ : K))
  wing (e) : Wing.Stocked A r g (fun b v => (s b v).wing e)

  mast : Band 0 A (fun b x => (m b x.1).mark x.2)
  freq (n i) : A (fun b x =>
    flare n ((m b x.1).mark x.2) * ((s b x.1).sail.freq x.2 i : KC))
  symbol_inv (n) : A (fun b x =>
    flare n ((m b x.1).mark x.2) * ↑(((s b x.1).sail.symbol (g b x.1) x.2)⁻¹ : K))

end Stave

/-! ## Interface with an earlier chart

In the backward build-up of the grammar for effective kernels, we also
need to be able to pass through operators of earlier colors. Here's the
geometry condition for a stave against a given earlier chart. In
particular it specifies tests of speed *on that chart*. We take as
arguments the limiting bandwidth `H` of its kernels, the chart `c`, and
its velocity `u` in slope parameter (relevant at appreciable pad).

* For hard or mask passage, measure the speed of the optical phase along
  an earlier ruling. Require clearance (in proper sub-ports).
* For tile passage the speed test uses the tile frequency. Here we allow
  for a part that **rides** the earlier ruling instead: tile characters can
  be gauged to commute past that motion.

The probes at a speed allow in particular for dyadic decomposition and
separation steps in collapsing an integral through a microscopic carrier.
In the hard/mask case the probe is at fixed offset and we need also width in
offset. So we ask for *relative* regularity: even the reciprocal of the
speed has the requisite offset width, which helps get control to the scale
of that speed. Relying on the clearance bound alone to estimate that width
could lose far too much for near-parallel encounters.
-/

namespace Wing

/-- Speed of the optical phase measured using velocity `u`. -/
def speed (u : K4 → K4) (g : K4 → M4) (f : Wing K) (z : K) (a : Coord K) : K :=
  let x := f.hit z a
  (-dotProduct (fun i => f.jac z a i 3) ((g x).mulVec (u x)))

end Wing

/-- Speed of tile phase. -/
def Sail.speed (u : K4 → K4) (s : Sail K) (x : K4) : K :=
  dotProduct (s.freq x) (u x)

/-- Hard/mask condition against earlier chart. -/
structure Wing.Against (A : Coeff) (r : Gear)
    (g : β → V → K4 → M4) (f : β → V → Wing K) (H : ℝ) (c : β → V → Chart K)
    (u : β → V → K4 → K4) : Prop where
  low {b v z a} :
    z ∈ r.band (1 / 10) (9 / 10) → Bright ((f b v).chart.light a) →
    Bright ((c b v).pad ((f b v).hit z a)) →
      Low (4 * r.pitch) ((f b v).speed (u b v) (g b v) z a)
  relative {b v z a} :
    z ∈ r.band (1 / 10) (9 / 10) → Bright ((f b v).chart.light a) →
    Bright ((c b v).pad ((f b v).hit z a)) →
      Hol (fun t => ((f b v).speed (u b v) (g b v) t a)⁻¹) (disc r.offset z)
  probe {z} (n) {χ : K → KC} (d : K) : z ∈ r.band (1 / 10) (9 / 10) →
    UniformZ H χ → (∀ x, 2 < |x| → χ x = 0) →
      Admits A f (fun b y =>
        let v := y.1
        flare n ((c b v).pad ((f b v).hit z y.2)) *
          χ ((f b v).speed (u b v) (g b v) z y.2 / d))

namespace Mast

/-- `x,y` joined by same ruling of earlier chart, with `y` a rider. -/
def Haul (m : Mast) (c : Chart K) (ride : K4 → K) (x y : K4) : Prop :=
  m.Afloat y ∧ ride y = 1 ∧
    ∃ a z : Coord K, a.1 = z.1 ∧ Bright (c.light a) ∧ Bright (c.light z) ∧
      c.pos a = x ∧ c.pos z = y

/-- Tile condition, with the classifier `ride` specified. -/
structure Against (A : Coeff) (r : Gear)
    (s : β → V → Sail K) (m : β → V → Mast) (H : ℝ) (c : β → V → Chart K)
    (u : β → V → K4 → K4) (ride : β → V → K4 → K) : Prop where
  coeff : A (fun b y => ride b y.1 y.2)
  decide {b v x} : Bright ((c b v).pad x) → Bright ((m b v).mark x) →
    ride b v x = 0 ∨ ride b v x = 1
  holds {b v x y} : (m b v).Haul (c b v) (ride b v) x y →
    (m b v).Afloat x ∧ ride b v x = 1
  twist {k} : r.Freq k → ∃ F G, A F ∧ A G ∧
    ∀ ⦃b v x y⦄, (m b v).Haul (c b v) (ride b v) x y →
      (m b v).tile k y = F b (v, y) * G b (v, x) * (m b v).tile k x
  low {b v x} : Bright ((c b v).pad x) → Bright ((m b v).mark x) →
    ride b v x = 0 → Low (r.b - r.pitch) ((s b v).speed (u b v) x)
  probe (n) {χ : K → KC} (d : K) : UniformZ H χ → (∀ x, 2 < |x| → χ x = 0) →
    A (fun b y =>
      let v := y.1
      flare n ((c b v).pad y.2) * flare n ((m b v).mark y.2) *
        (1 - (ride b v y.2 : KC)) * χ ((s b v).speed (u b v) y.2 / d))

end Mast

/-- Geometry condition against earlier chart. -/
structure Stave.Against (A : Coeff) (r : Gear) (g : β → V → K4 → M4)
    (s : β → V → Stave K) (m : β → V → Mast) (H : ℝ) (c : β → V → Chart K)
    (u : β → V → K4 → K4) : Prop where
  wing (e) : Wing.Against A r g (fun b v => (s b v).wing e) H c u
  mast : ∃ ride, Mast.Against A r (fun b v => (s b v).sail) m H c u ride

/-! ## Freeing guards

Sometimes the same construction will be tested both with its ruling
movement guards, and with the guards freed (set to one). The guards
don't enter many of the formulas themselves.
-/

section
variable {S : Type} [One S]

def DSL.Warp.free (p : Warp S) : Warp S :=
  {p with plus := fun _ => 1, minus := fun _ => 1}

def Wing.free (f : Wing S) : Wing S :=
  {f with warp := f.warp.free}

def Stave.free (s : Stave S) : Stave S :=
  {s with wing := fun e => (s.wing e).free}

end

open Ultra

namespace DSL.Warp

theorem Renders.free {p : Warp K} {q : Hy (Warp ℝ)} (h : p.Renders q) :
    p.free.Renders q.free where
  plus := .const .one
  minus := .const .one
  __ := h

theorem Legal.free {c} {p : Warp K} (h : p.Legal c) :
    p.free.Legal c where
  plus _ := ⟨zero_le_one, le_rfl⟩
  minus _ := ⟨zero_le_one, le_rfl⟩
  antitone_plus _ := antitone_const
  monotone_minus _ := monotone_const
  deck_plus _ := rfl
  deck_minus _ := rfl
  __ := h

theorem Quality.free {w cost c} {p : V → Warp K} (h : Warp.Quality w cost c p) :
    Warp.Quality w cost c (fun v => (p v).free) where
  legal v := (h.legal v).free
  plus := ⟨.const _, fun _ _ _ _ => .const _⟩
  minus := ⟨.const _, fun _ _ _ _ => .const _⟩
  __ := h

end DSL.Warp

namespace Wing

variable {r : Gear}

theorem Renders.free {f : Wing K} {u : Hy (Wing ℝ)} (h : f.Renders u) :
    f.free.Renders u.free where
  warp := h.warp.free
  __ := h

theorem Aperture.free {f : Wing K} (h : f.Aperture r) : f.free.Aperture r where
  guard_plus _ _ _ := rfl
  guard_minus _ _ _ := rfl
  __ := h

theorem Legal.free {g} {f : Wing K} (h : f.Legal r g) :
    f.free.Legal r g where
  warp := h.warp.free
  aperture := h.aperture.free
  diagram := { h.diagram with }
  periods := { h.periods with }
  plain u := { h.plain u with }
  deck b s := { h.deck b s with }
  pose mem b := { h.pose mem b with }
  calibration b := { h.calibration b with }
  mesh b := { h.mesh b with }
  __ := h

theorem Quality.free {f : V → Wing K} (h : Wing.Quality r f) :
    Wing.Quality r (fun v => (f v).free) where
  warp := h.warp.free
  rates b := { h.rates b with }
  __ := h

theorem Stocked.free {A g} {f : β → V → Wing K} (h : Wing.Stocked A r g f) :
    Wing.Stocked A r g (fun b v => (f b v).free) where
  pose hz := { h.pose hz with }
  __ := h

theorem Against.free {A g H c u} {f : β → V → Wing K} (h : Wing.Against A r g f H c u) :
    Wing.Against A r g (fun b v => (f b v).free) H c u :=
  { h with }

end Wing

namespace Stave

variable {r : Gear}

theorem Renders.free {s : Stave K} {t : Hy (Stave ℝ)} (h : s.Renders t) :
    s.free.Renders t.free where
  wing e := (h.wing e).free
  __ := h

theorem Legal.free {g} {s : Stave K} (h : s.Legal r g) :
    s.free.Legal r g where
  wing e := (h.wing e).free
  __ := h

theorem Quality.free {g} {s : V → Stave K} (h : Stave.Quality r g s) :
    Stave.Quality r g (fun v => (s v).free) where
  legal v := (h.legal v).free
  wing e := (h.wing e).free
  __ := h

theorem Stocked.free {A g m} {s : β → V → Stave K} (h : Stave.Stocked A r g s m) :
    Stave.Stocked A r g (fun b v => (s b v).free) m where
  wing e := (h.wing e).free
  __ := h

theorem Against.free {A g m H c u} {s : β → V → Stave K}
    (h : Stave.Against A r g s m H c u) :
    Stave.Against A r g (fun b v => (s b v).free) m H c u where
  wing e := (h.wing e).free
  __ := h

end Stave

theorem Mast.Legal.free {r : Gear} {s : Stave K} {m : Mast} (h : m.Legal r s) :
    m.Legal r s.free :=
  { h with }

theorem Mast.Quality.free {r : Gear} {s : V → Stave K} {m} (h : Mast.Quality r s m) :
    Mast.Quality r (fun v => (s v).free) m where
  legal v := (h.legal v).free
  __ := h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
