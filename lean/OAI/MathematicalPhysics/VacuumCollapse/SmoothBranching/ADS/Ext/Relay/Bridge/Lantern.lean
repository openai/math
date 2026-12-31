module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bulb

/-!
# Lantern criteria for a bridge pencil

Build the geodesic pieces without making any paint decisions yet.
See `Board`, `Slab`, `Bulb`.

We want something quite simple on the whole slab: a chart in
**unwrapped** coordinates with especially good C¹ control, stable
between years and under time/longitude motions. We will be able to
paint this chart mostly using its accuracy and some rules about
transport through changes of metric.

Criteria here:

* `Glows`: at one year. Chart geometry. Regularity.
* `Lit`: the actual lamp (shot), with costs.
* `Chimes`: identity of launch data including under symmetries.
* `Abides`: precision from one year to the next.
* `Focused`: at the top of the bridge, when extra finesse needed for tangency.

Later additional tests about motion (for sharper wages).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc
open scoped Matrix
open Silo Stave Stage

/-! ## Families -/

variable [Request] [Design] [Forecast] [Tube] [Zoom]

/-- Family of bulbs from a brochure. -/
def bulb (i : Stick) (b : Brochure) (e : Bool) (v : K) : Bulb K :=
  Tube.fire b.print (b.ledger v) i e

namespace Lantern

/-- Refrain: our deck jump (per turn in longitude) and time jump,
before applying gain, in *unsigned* physical coordinates. -/
def refrain (i : Stick) (t z : K) : K :=
  t / K.sqrt 27 + K.real (Tube.slope i) * z

def tile (s : K) (e : Bool) (f : Bulb K) (q : KV 4) : K :=
  f.half.fringe.tile (enc s e q).1

/-- Normalized tile. -/
def normalized (s : K) (e : Bool) (f : Bulb K) (q : KV 4) : K :=
  tile s e f q / f.gain

/-- Uniform rendering. -/
structure Render (f : Bulb K) (g : Hy (Bulb ℝ)) : Prop where
  bare : f.half.bare.BareRender g.half.bare
  run : Models f.run g.run

def tau (i : Stick) (b : Brochure) : K :=
  b.slip.leaflet.tau i.cell

/-- The two wings are opposite orientations on the bridge. -/
structure TwoWay (s : K) (f : Bool → Bulb K) : Prop where
  run {q} : q ∈ Plate.eq.slab 0 → ∀ e, (f (!e)).run (back q) = (f e).run q
  tile {q} : q ∈ Plate.eq.slab 0 → ∀ e, tile s (!e) (f (!e)) (back q) = - tile s e (f e) q

/-- Shift error for simultaneous changes of spectator, time, and
longitude. More than pays for their effect on certain shoulders.
Here include also the option of a large change. -/
structure Drift (p : Plate) (f : K → Bulb K) (ε : K) : Prop where
  le {v w t z δ : K} {q} :
    (δ = 1 ∨ (|w-v| ≤ δ ∧ |t| ≤ δ ∧ |z| ≤ δ ∧ δ ≤ 1)) → q ∈ p.slab 0 →
    Cart.size ((f w).run (shift t z q) - shift t z ((f v).run q)) ≤ δ * ε

/-- Width fee for chart geometry (here w should include a contribution
for costs at fixed powers of d). -/
def fee (w : ℝ) := 10^20 * w

/-! ## The charts -/

variable [Block]

/-- A stick during one year. This criterion does not mention tolls:
we can use it even when not firing the lamp. -/
structure Glows (i : Stick) (b : Brochure) (w : ℝ) : Prop where
  metric (e v) : (bulb i b e v).half.guide.g = b.nom v
  tau (e v) : (bulb i b e v).half.tau = tau i b
  port (e v) : (bulb i b e v).half.port = K.real (Tube.port i)
  render {v} {l : Hy (Ledger ℝ)} : (b.ledger v).Link l →
    ∀ e, Render (bulb i b e v) (Tube.raw b.print l i e)
  shape (e v) :
    i.plate.Shape (Wing.sign e) (b.hall.d ^ s 280) (bulb i b e v).run
  pos {q} : q ∈ i.plate.slab 0 → ∀ e v,
    let f := bulb i b e v
    f.half.win.pos (enc b.hall.s e q) = cart b.hall.s (f.run q)
  start {q} : q ∈ i.plate.slab 0 → q 3 = 0 → ∀ e v,
    (bulb i b e v).run q =
      vec4 (q 0) (q 1) (q 2) (Wing.sign e * K.real i.plate.lat)
  wide (e) : UniformZ (fee w) (fun z : K × KV 4 => (bulb i b e z.1).run z.2)
  drift (e) : Drift i.plate (bulb i b e) (b.hall.d ^ s 640)
  opposite : i.plate = .eq → ∀ v, TwoWay b.hall.s (fun e => bulb i b e v)
  gain (e v e' v') : (bulb i b e v).gain = (bulb i b e' v').gain
  tuned (e v) : (bulb i b e v).gain ∈ Set.Icc 0.5 2
  pitch (e v j k) : IntK j → IntK k →
    IntK ((bulb i b e v).gain * refrain i (j * (2*K.pi)) (k * (2*K.pi)) /
      Lantern.tau i b)
  tile_lip (e v) {q q'} : q ∈ i.plate.slab 0 → q' ∈ i.plate.slab 0 →
    |tile b.hall.s e (bulb i b e v) q' - tile b.hall.s e (bulb i b e v) q| ≤
      10 * Cart.size (q' - q)

/-! ## Lighting up -/

def gear (i : Stick) (b : Brochure) (t : Toll) : Gear :=
  t.gear b.slip.year b.slip.leaflet i.cell (K.real (Tube.port i)) true

variable [Grain]

/-- Strong prices including the coincidence-angle test.
Tile-gradient points almost along the negative dual of the ruling. -/
structure BrightShot (c₀ : ℝ) (r : Gear) (f : K → Half K) (v : K) (a : Coord K) : Prop where
  seat : (f v).Seat r a
  atSeat : Half.AtSeat r f v a
  cost {d} : Price 0 d →
    Price 0 (difZ (fun z : K × Coord K => (f z.1).guide.Z z.2) (v,a) d)
  jac : Low 0 ((f v).guide.jac a).det
  time : ExactPrice 0 ((f v).guide.heading a 0)
  square : ExactPrice 0 ((f v).square a)
  rate : ExactPrice 0 ((f v).shot.rate a)
  speed : K.real c₀ ≤ (f v).shot.rate a
  separation : ExactPrice 0 ((f v).shot.separation a)
  symbol : Cart.size (9 • (f v).grad a +
    ((f v).guide.g ((f v).guide.Z a)) *ᵥ (f v).guide.heading a) ≤ K.real (Grain.p ^ 20)

structure ReadyHalf (p : Plate) (spin : K) (e : Bool) (r : Gear)
    (f : K → Half K) : Prop where
  fit (v) : (f v).BaseFit r
  grid (v l) : (f v).Grid r l
  platform : Half.Platform r f
  thread (v l) : Half.Thread r f v l
  bright : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {q}, q ∈ p.slab 0 →
    ∀ v, BrightShot c₀ r f v (enc spin e q)

def Lit (i : Stick) (b : Brochure) (t : Toll) : Prop :=
  ∀ e, ReadyHalf i.plate b.hall.s e (gear i b t)
    (fun v => (bulb i b e v).half.bare)

/-! ## The symmetries

Launch data can be compared directly (even pointwise for the
equatorial variables). The run itself is then compared by locality
of geodesics.
-/

def yaw (i : Stick) (b : Brochure) (e : Bool) (v : K) (l : Launch K) : K :=
  if i.plate = .eq then
    let q := dec b.hall.s e (l,0)
    Wing.sign e * (b.ledger v).graze.ζ (q 0) (q 2) (q 1)
  else 0

def turned (t z : K) : Prop := IntK (t / (2*K.pi)) ∧ IntK (z / (2*K.pi))

/-- t,z physical increments, from one bulb to another with this same wing. -/
def jump (e : Bool) (t z : K) : Launch K :=
  vec3 (Wing.sign e * t / K.sqrt 27) (Wing.sign e * z) 0

/-- Mesh pattern shared by a pair of bulbs with common ticket. Also
specifies base jump via `shift`: amount per unit of *oriented*
longitude. -/
structure Net where
  knit : Launch K → Launch K
  fine : Launch K → K
  shift : K

structure Net.Fits (i : Stick) (b : Brochure) (n : Net) : Prop where
  knit (e v) : (bulb i b e v).half.knit = n.knit
  fine (e v) : (bulb i b e v).half.fine = n.fine
  knit_add (l k) : n.knit (l + k) = n.knit l + n.knit k
  fine_add (l k) : n.fine (l + k) = n.fine l + n.fine k
  knit_int {t z} : turned t z → ∀ e j, IntK (n.knit (jump e t z) j)
  mask_int {t z} : turned t z → ∀ e, IntK (
    b.slip.leaflet.ratio i.cell * (n.shift * (jump e t z 1)) + n.fine (jump e t z))

/-- Chime at a pair of launch labels. -/
structure Chime (f g : Half K) (l k : Launch K)
    (pos : K4 → K4) (m : Matrix (Fin 4) (Fin 4) K)
    (tileJump baseJump : K) : Prop where
  point : g.guide.q k = pos (f.guide.q l)
  lead : g.guide.lead k = m *ᵥ f.guide.lead l
  j : g.guide.j k = f.guide.j l
  q : g.q k = f.q l
  p : g.p k = f.p l
  tile : g.fringe.tile k - f.fringe.tile l = tileJump
  base : g.fringe.base k - f.fringe.base l = baseJump
  tilt : g.fringe.tilt k = f.fringe.tilt l
  focus : g.fringe.focus k = f.fringe.focus l
  bias : g.fringe.bias k = f.fringe.bias l

def Chimes (i : Stick) (b b' : Brochure) : Prop :=
  ∃ n : Net, n.Fits i b ∧ n.Fits i b' ∧
    ∀ e v w,
      let f := bulb i b e v
      (∀ t z l, yaw i b e v l = yaw i b' e w (l + jump e t z) →
        Chime f.half (bulb i b' e w).half l (l + jump e t z)
          (AxK.shiftT t ∘ AxK.rot z) (AxK.rotM z)
          (Wing.sign e * f.gain * refrain i t z) (n.shift * (jump e t z 1))) ∧
      (∀ l, yaw i b e v l = yaw i b' (!e) w l →
        Chime f.half (bulb i b' (!e) w).half l l AxK.rev AxK.revM 0 0)

/-! ## Consecutive years -/

def depth (b : Brochure) : ℝ := b.slip.x * c 170

/-- Even as the fine mesh and wavelengths change, preserve the
large-scale geometry with high precision. -/
structure Abides (i : Stick) (b b' : Brochure) : Prop where
  run (e v) {q} : q ∈ i.plate.slab 0 →
    Price (depth b) ((bulb i b' e v).run q - (bulb i b e v).run q)
  tile (e v) {q} : q ∈ i.plate.slab 0 →
    Price (depth b)
      (normalized b'.hall.s e (bulb i b' e v) q - normalized b.hall.s e (bulb i b e v) q)
  velocity (e v) {q} : q ∈ i.plate.slab 0 →
    Price (depth b) (
      (bulb i b' e v).half.guide.heading (enc b'.hall.s e q) -
      (bulb i b e v).half.guide.heading (enc b.hall.s e q))

/-! ## Precision at the top of the bridge

Meridian approximations everywhere will suffice except for a few
special estimates near the top. Compare `RSky.Vane` tests on the
*inverse*.
-/

/-- Porch near launch (here for the equatorial plate). -/
def porch (b : Brochure) (q : KV 4) : Prop :=
  |q 2 - 0.24| ≤ b.hall.d ^ s 270.9 ∧ |q 3| ≤ b.hall.d ^ s 270.9

structure Focused (i : Stick) (b : Brochure) (dw : ℝ) : Prop where
  drop (v) {q} : porch b q →
    let m := b.hall.m
    let x := (bulb i b false v).run q
    |q 2 - x 2 - (0.26 / 0.75 / 2) * (x 3)^2| ≤
      1e-10 * (x 3)^2 + m * K.sqrt (K.sqrt m) * |x 3|
  drift : dw = 1 → ∀ (v w t z) {q}, porch b q →
    Price (1.1 * s 800)
      ((bulb i b false w).run (shift t z q) - shift t z ((bulb i b false v).run q))
  low (v j) : j ∈ Set.Icc 1 3 → ∀ {q}, porch b q → ∀ ds, Cart.size ds ≤ 1 →
    Cart.size (iterZ j (bulb i b false v).run q ds) ≤ (b.hall.d ^ s 719)⁻¹
  launch (v) {q} : porch b q → q 3 = 0 →
    let g := Harbor.chart AxK.polar (b.nom v) (physical b.hall.s q)
    ∀ u : KV 4,
      let k := g *ᵥ u
      u ⬝ᵥ k = 0 → 0 < u 3 →
      k 0 = -1 →
      k 1 = -K.sqrt 27 * (1/2 + (b.hall.s * q 2)/10^5) →
      k 2 = (b.ledger v).graze.ζ (q 0) (q 2) (q 1) →
      ∃ c : K,
        difZ (bulb i b false v).run q (vec4 0 0 0 c) =
          Function.update u 2 (u 2 / b.hall.s)

/-! ## Requirement in our calendars -/

variable [Aperture] [Vista] [Bell]
variable [AlmanacTables] [Desk] [Calendar]

def cost (a : Stagebill) : ℝ := Calendar.dw * s 650 + a.w

def Budget (a : Stagebill) (t : Toll) : Prop :=
  10^99 * cost a ≤ t.charge ∧ 0 ≤ t.fee ∧ 0 ≤ t.η

def sunny (a : Stagebill) : Prop :=
  SharpSun Calendar.dw a.b.hall.s Calendar.slow a.b.nom

/-- The requirements above, in context, for any stick with good plate. -/
structure Tests (p : Province) (i : Stick) : Prop where
  glows {a : Stagebill} : a.OK p → Glows i a.b (cost a)
  lit {a : Stagebill} : a.OK p → ∀ t, Budget a t → Lit i a.b t
  chimes {a a' : Stagebill} : a.OK p → a'.OK p → a.b.toTicket = a'.b.toTicket →
    Chimes i a.b a'.b
  abides {e : Ensemble} : e.OK p → Abides i e.y.b e.z.b
  focused {a : Stagebill} : a.OK p → i.plate = .eq → sunny a →
    DawnTop Calendar.dw a.b.hall.d a.b.hall.m a.b.hall.s a.b.nom →
      Focused i a.b Calendar.dw

end Lantern

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
