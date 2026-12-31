module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Table
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho

/-!
# Glider connectors: the flights

Central congruences in the glider pencils of ADS rgeo. Here is the
interface for shooting rays near the gliders. We can

* shoot at unit speed and attain estimates even of the low derivatives
  on the geometry scales,
* modulate speed, shoot with a tile strip, attain the right chirp and
  the quantitative Jacobi column rotation,
* reach exact stationarity and have even the chirp calibrations behave
  very regularly (despite the presence of potentially very fine strips).

The last point applies in through-cylinders where the metric exactly
agrees with the original one.

Speed modulation is at the level of restricted covectors on launches.
We have paired pencils, and work throughout with labels **always**
anchored to the first partner; see `Table`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Geod DSL T.Glide Ultra
open ZoomCalc.Cart (size)
open scoped Matrix

section
variable [Request] [Design] [Block] [Zoom]

/-- Condition for shooting near the gliders. The nomination g is close to
the stationary metric through two derivatives. -/
structure Air (h : Hall K) (w : ℝ) (g : Background K) : Prop where
  width : UniformZ w g
  symm (x) : (g x).IsSymm
  drift (n : ℕ) : n ≤ 2 → ∀ {x}, |h.level x| ≤ 100 * tip h →
      ∀ v : Fin n → K4, (∀ i, size (v i) ≤ 1) →
        size (iterZ n (g - h.ann.gCart) x v) ≤ h.d ^ s 649

variable (h : Hall K)

/-- A generous width fee for persistent geometry. -/
def fare (dw : ℝ) : ℝ :=
  dw * s 619

/-- A tolerance to fast-changing geometry on the unit trajectories. -/
def toll : K :=
  (h.d ^ s 603)⁻¹

/-- Domain for the launch. -/
def Base (l : Launch K) : Prop :=
  |level h.ann l| ≤ 5 * tip h

/-- Quiet at a particular level. -/
def Still (g : Background K) (l : Launch K) : Prop :=
  ∃ r, |level h.ann l| < r ∧ ∀ x, |h.level x| ≤ r → g x = h.ann.gCart x

/-- Time bounds for the torque tests (by partner shape). -/
def range : Model → K
  | .right => 2 * h.ann.offR
  | .left => 2 * h.ann.offL
  | .long => K.pi / 2

/-- Units for the geodesic travel estimates. -/
def scale : Scale :=
  let u := h.ann.len / h.h
  ⟨u, u⟩

def Table.ref (p : Table K) (m : Model) (e : Bool) (a : Coord K) : Phase K :=
  let b := h.ann.toSpine
  let y := p.track h.ann e (m.leg e).hinge a
  let x := b.chart y
  let v := difZ b.chart y (b.vel y)
  (x, b.gCart x *ᵥ ((-Wing.sign e : K) • v))

variable (dw : ℝ)

/-- Render a table through its base region. -/
structure Table.Link (p : Table K) (r : Hy (Table ℝ)) : Prop where
  q (e : Bool) : ModelsOn (p.q e) (r.q e) {l | Base h l}
  lead (e : Bool) : ModelsOn (p.lead e) (r.lead e) {l | Base h l}
  shiftT : Models p.shiftT r.shiftT
  shiftZ : Models p.shiftZ r.shiftZ
  axial : Models p.axial r.axial
  knob : Reads p.knob r.knob

def Table.moves (p : Table K) (x : K) : K × K × K :=
  (p.shiftT x, p.shiftZ x, p.axial x)

variable (m : Model) (p : Table K)

/-- Clipped geometry and launch formulas. -/
structure Clipped : Prop where
  shifts : UniformZ (fare dw) p.moves
  axial (x) : Between (toll h) (-p.axial x)
  stable (x) : |p.axial x / p.axial 0 - 1| ≤ 0.001
  speed (x) : size (difZ p.moves x 1) ≤ toll h
  short : m ≠ .long → p.shiftT = 0 ∧ p.shiftZ = 0
  knob : Between (toll h) p.knob
  q (e l) : Base h l →
    p.q e l = h.ann.chart (p.origin h.ann e (m.leg e).hinge l)
  lead (e l) : Base h l →
    let u := p.origin h.ann e (m.leg e).hinge l
    p.lead e l = (Wing.sign e : K) • difZ h.ann.chart u (h.ann.toSpine.vel u)

/-! ## Stability of the unit trajectories -/

section
variable (e : Bool) (g : Background K)

abbrev Table.unit : Guide K :=
  p.guide h.ann g e 1

def Table.displacement (a : Coord K) : Phase K :=
  (p.unit h e g).ride a - p.ref h m e a

local notation "u" => Table.unit h p e g

/-- Low orders. -/
structure Cruise (a : Coord K) : Prop where
  small : size (p.displacement h m e g a) ≤ h.d ^ s 641
  drift (v) : size v ≤ 1 →
    size (difZ (p.displacement h m e g) a v) ≤ h.d ^ s 641
  speed (v) : size v ≤ 1 → size (difZ (u).ride a v) ≤ toll h
  still : Still h g a.1 → p.displacement h m e g a = 0

end

/-- Two adequate nominations within ε. -/
def Neighbor (g g' : Background K) (ε : K) : Prop :=
  0 ≤ ε ∧ ∀ {x}, |h.level x| ≤ 100 * tip h →
    size ((g - g') x) ≤ ε ∧
      (∀ v, size v ≤ 1 → size (difZ (g - g') x v) ≤ ε)

/-! ## Modulation -/

section
variable (e : Bool)

/-- Condition for a single shot (unit modulation also allowed).
The launch width is charged with `w`. -/
structure Board (g : Background K) (F : K → K) (w : ℝ) (a : Coord K) : Prop where
  fare : 100 * fare dw ≤ w
  base : Base h a.1
  time : |a.2| ≤ 10
  air : Air h w g
  /-- Suffices to know this germ of F. -/
  smooth : FairZ (w / 10) a.1 (F ∘ level h.ann)
  norm : F (level h.ann a.1) ∈ Set.Icc 0.9 1.1

def scaleTime (F : K → K) (a : Coord K) : Coord K :=
  (a.1, F (level h.ann a.1) * a.2)

section
variable (g : Background K) (F : K → K)
local notation "d" => Table.guide p h.ann g e F
local notation "u" => Table.unit h p e g

/-- Stable shooting on a board. Modulation may vary rapidly with the
labels, but doesn't jeopardize the determinant. -/
structure Shoots (w : ℝ) (a : Coord K) : Prop where
  ready : (d).Ready w (scale h) a
  jac : Between (toll h) |((d).jac a).det|
  frame : Between (toll h) |((d).frame a.1).det|
  socket : Still h g a.1 →
    ((d).target a).b = F (level h.ann a.1) ∧
    ((d).target a).delta = F (level h.ann a.1) ^ 2
  pos : (d).Z a = (u).Z (scaleTime h F a)
  momentum : ((d).ride a).2 = F (level h.ann a.1) • ((u).ride (scaleTime h F a)).2
  det : ((d).jac a).det = F (level h.ann a.1) * ((u).jac (scaleTime h F a)).det

end

/-! ## Torque -/

/-- Columns used in the torque test, by tails. -/
def Table.chirp {R : Type} [Field R] (t : Table R) : Model → Mat2 R
  | .long => !![t.knob, 0; 1/5, 1]
  | _ => !![t.knob, 0; 0, 1]

/-- Shared and Killing axes. -/
def Table.shaft (g : Background K) (F : K → K) (f : Fringe K)
    (l : Launch K) : Shaft where
  d := p.guide h.ann g e F
  f := f
  ℓ := l
  u := ![0, 0, 1]
  v := ![h.ann.cz (-l 2), h.ann.ct (-l 2), 0]

/-- Modulation and torque test inputs, at a point of interest. -/
structure Roll where
  g : Background K
  F : K → K
  f : Fringe K
  w : ℝ
  a : Coord K

namespace Roll

abbrev shaft (r : Roll) :=
  p.shaft h e r.g r.F r.f r.a.1

abbrev t (r : Roll) := r.a.2

def strength (r : Roll) : K := r.F (level h.ann r.a.1)

structure Matched (r : Roll) : Prop where
  board : Board h dw r.g r.F r.w r.a
  lap : |r.strength h * r.t| ≤ range h m
  ready : (r.shaft h p e).Ready r.w (scale h) r.t
  kappa : (r.shaft h p e).kappa = 0
  bias : r.f.bias = 0

def report (r : Roll) :=
  let o := r.shaft h p e
  (o.b r.t, o.G r.t, difZ o.G r.t 1)

def mix (r : Roll) :=
  (r.shaft h p e).lo⁻¹ * p.chirp m

def gram (r : Roll) :=
  Geod.mix (r.mix h m p e) ((r.shaft h p e).G r.t)

def rate (r : Roll) :=
  Chirp.numerator (r.gram h m p e)
    (Geod.mix (r.mix h m p e) (difZ (r.shaft h p e).G r.t 1))

/-- The torque guarantees, for any matched fringe. -/
structure Turns (r : Roll) : Prop where
  twist : (r.shaft h p e).twist = -(r.strength h * h.ann.len ^ 2)
  bound : size (r.report h p e) ≤ toll h
  ratio : Between (toll h) ((r.shaft h p e).b r.t)
  det : Between (toll h) (r.gram h m p e).det
  diagonal : Between (toll h) (r.gram h m p e 0 0)
  torque : Between (toll h) (r.rate h m p e)

end Roll

end

/-! ## Contract -/

structure Operates : Prop where
  clipped : Clipped h dw m p
  cruise (e) {g w} : Air h w g → fare dw ≤ w →
    ∀ {a}, Base h a.1 → |a.2| ≤ 12 → Cruise h m p e g a
  compare (e) {g g' w ε} : Air h w g → Air h w g' → fare dw ≤ w →
    Neighbor h g g' ε → ε ≤ h.d ^ s 645 →
    ∀ {a : Coord K}, Base h a.1 → |a.2| ≤ 12 →
      size ((p.unit h e g).ride a - (p.unit h e g').ride a) ≤ toll h * ε
  shoot (e) {g F w a} : Board h dw g F w a → Shoots h p e g F w a
  turn (e) {r} : Roll.Matched h dw m p e r → Roll.Turns h m p e r
  sharp {e r r'} :
    Roll.Matched h dw m p e r → Roll.Matched h dw m p e r' →
    Still h r.g r.a.1 → Still h r'.g r'.a.1 →
    ∀ {ε}, size (r.a - r'.a) ≤ ε → |r.strength h - r'.strength h| ≤ ε →
      size (r.report h p e - r'.report h p e) ≤ toll h * ε

variable [Forecast] [T.Ridge] [Loop] [Cap]

/-- Standing conditions, with smallness threshold. -/
structure Station (b : ℝ) : Prop where
  small : h.d ≤ K.real b
  main : h.lane = .main
  data :
    ∃ mag r w, T.Magnitude.Valid mag dw ∧ mag.pow 1 = h.d ∧ mag.h = h.h ∧
      w ≤ dw * s 602 ∧ Echoed ⟨mag, .main⟩ h.ann r w

end

/-- Builder and threshold. -/
class FlightTheory [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] where
  printer : Printer
  threshold : ℝ
  pos : 0 < threshold
  operates :
    ∀ [Zoom] {h : Hall K} {dw : ℝ}, Station h dw threshold →
      ∀ m, Operates h dw m (printer.tables h m)
  link :
    ∀ [Zoom] {h : Hall K} {dw : ℝ}, Station h dw threshold →
      ∀ {r : Hy (Hall ℝ)}, Reads h.d r.d → h.ann.Link r.ann →
        ∀ {τ : Hy ℝ}, Fine (fare dw) τ →
          ∀ m : Model, Table.Link h (printer.tables h m) (printer.raw τ r m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
