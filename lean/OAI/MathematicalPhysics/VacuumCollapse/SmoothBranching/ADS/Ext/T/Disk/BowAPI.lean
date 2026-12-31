module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Shot.Definitions

/-!
# Warm geometry for private disk beams

This is one part of making geometry for a private disk, cf. ADS
`tprivate`: from a near-flat metric on the belt and a gauge
certificate (`Warm`), we want a shot we can feed to
the lens. We use either an outer or inner pencil (also an awake/asleep
bit for making dummy wings).

We work in two stages, the first purely in normalized coordinates.
See also `Rays`.

* Make a `Charting`: inverse pair between belt label space
  and belt position space. The map `trail` (label to position)
  should be true to the rays through a working region (`Line`).
* With a `Setup` (fixed) and a `Load` (allowed to vary with spectators),
  use this to produce a `Shot`. In particular make the deck
  multiply-covered `Chart`, register the apertures and achieve
  the turning rate in suitable physical units.
* The zoom construction comes with real procedures (without need
  of any real gauge).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
namespace Bow
open Ultra ZoomCalc DSL Stave Relay.Lens
open ZoomCalc.Cart (size)
open scoped Matrix

/-! ## Going between labels and positions -/

structure Charting (A : Type) where
  trail : Space A → Space A
  back : Space A → Space A

structure Tool where
  sim [Zoom] : Mount K → Metric K → Charting K
  real : ℝ → Mount ℝ → Metric ℝ → Charting ℝ
  cut : ℝ

namespace Charting

variable [Zoom]

structure Slice (ε : K) (m : Mount K) (γ : Metric K) (f : Charting K) : Prop where
  ray {a} : m.Line a → Ray ε m γ f.trail a
  left (a) : f.back (f.trail a) = a
  right (U) : f.trail (f.back U) = U
  scene {U} : m.Scene U → m.Line (f.back U)
  near_back {U} : m.Line (f.back U) → size (f.back U - m.flatBack U) ≤ ε ^ 10
  trail_low (a) : Low 0 (jac f.trail a).det
  back_low (U) : Low 0 (jac f.back U).det

variable {ρ : Type}
local notation "V" => (ρ → K)

/-- Positioning guarantees. -/
structure Law (w : ℝ) (ε : K) (m : Mount K) (γ : V → Metric K) (f : V → Charting K) :
    Prop where
  slice (v) : Slice ε m (γ v) (f v)
  trail : UniformZ (10 ^ 30 * w) (fun z : V × Space K => (f z.1).trail z.2)
  back : UniformZ (10 ^ 30 * w) (fun z : V × Space K => (f z.1).back z.2)
  trail_rate (y) {h} : Price 0 h →
    Price 0 (difZ (fun z : V × Space K => (f z.1).trail z.2) y h)
  back_rate (y) {h} : Price 0 h →
    Price 0 (difZ (fun z : V × Space K => (f z.1).back z.2) y h)

structure Renders (f : Charting K) (F : Hy (Charting ℝ)) : Prop where
  trail : Models f.trail F.trail
  back : Models f.back F.back

structure Shift (t z : K) (f f' : Charting K) : Prop where
  trail (a) : f'.trail (a + shift t z) = f.trail a + shift t z
  back (U) : f'.back (U + shift t z) = f.back U + shift t z

/-- Validity including renderability and compatibility across different
uses related by fiber translations. -/
structure Works (d : Tool) (w : ℝ) (ε : K) (m : Mount K) (γ : V → Metric K) : Prop where
  law : Law w ε m γ (fun v => d.sim m (γ v))
  renders (v) {τ : K} (tiny : High (10 ^ 30 * w) τ) (pos : 0 < τ)
    {T : Hy ℝ} {M : Hy (Mount ℝ)} {G : Hy (Metric ℝ)} :
    Reads τ T → m.Renders M → Models (γ v) G →
      Renders (d.sim m (γ v)) (d.real T M G)
  shift (v) {ρ' : Type} [Finite ρ'] {w' ε'} {γ' : (ρ' → K) → Metric K} :
    Warm w' ε' m γ' → ε' ≤ K.real d.cut → ∀ v' t z,
    (∀ U, mer U < 3 → γ' v' (U + shift t z) = γ v U) →
    Shift t z (d.sim m (γ v)) (d.sim m (γ' v'))

end Charting

def Tool.Sound (d : Tool) : Prop :=
  0 < d.cut ∧ ∀ [Zoom] {ρ : Type} [Finite ρ] {w ε} {m : Mount K} {γ : (ρ → K) → Metric K},
    Warm w ε m γ → ε ≤ K.real d.cut → Charting.Works d w ε m γ

class Pilot : Prop where
  create : ∃ d : Tool, d.Sound

private instance : Nonempty Tool :=
  ⟨⟨fun _ _ => ⟨id, id⟩, fun _ _ _ => ⟨id, id⟩, 0⟩⟩

@[no_expose] def tool : Tool := Classical.epsilon Tool.Sound

theorem tool_sound [Pilot] : tool.Sound :=
  Classical.epsilon_spec Pilot.create

/-! ## Making the shot -/

/-- Fixed inputs. The position in ambient coordinates from belt coordinates
is via `port`, with inverse sheets via `scan`. The knit mesh uses
`diag`; `fine` gives the linear mask correction. -/
structure Setup (A : Type) where
  mount : Mount A
  len : A
  awake : Bool
  port : Space A → Space A
  scan : Branch → Space A → Space A
  share : Branch → Space A → A
  tau : A
  diag : Launch A
  fine : Launch A

/-- Variable inputs. The two walls are used in canvas and lighting respectively. -/
structure Load (A : Type) where
  g : Metric A
  wall : Space A → A
  wallLight : Space A → A

/-- Operations for K and real versions of the recipe. -/
structure Ops (A : Type) where
  sqrt : A → A
  step : A → A

def ops [Zoom] : Ops K := ⟨K.sqrt, K.smoothTransition⟩
def rawOps : Ops ℝ := ⟨Real.sqrt, Real.smoothTransition⟩

variable {A : Type} [Field A]

/-- Ramp from a to b, either orientation. -/
def ramp (o : Ops A) (a b x : A) : A := o.step ((x - a) / (b - a))

def cutoff (o : Ops A) (a b x : A) : A :=
  ramp o b a x * ramp o b a (-x)

namespace Mount
variable (m : Mount A) (o : Ops A)

def band (i j p q r s y : A) : A :=
  if m.inner then cutoff o (i * m.ℓ) (j * m.ℓ) y
  else ramp o (q * m.ℓ) (p * m.ℓ) (-y) * ramp o s r (-y)

def shine (y : A) : A :=
  m.band o 0.43 0.45 2 1.9 0.65 0.67 y

def canvas (a : Space A) : A :=
  m.band o 0.47 0.49 1.85 1.8 0.7 0.72 (a 2) *
    cutoff o 1.3 1.35 (a 3)

def light (a : Space A) : A :=
  m.band o 0.51 0.52 1.7 1.65 0.75 0.77 (a 2) *
    cutoff o 1.45 1.5 (a 3)

def ink (a : Space A) : A :=
  m.band o 0.53 0.54 1.62 1.6 0.8 0.81 (a 2) *
    cutoff o 1.6 1.65 (a 3)

def hinge (s : A) : A := ramp o (-0.02 * m.ℓ) (0.02 * m.ℓ) s

def gate (s : A) : A := ramp o (0.1 * m.ℓ) (0.05 * m.ℓ) s

end Mount

namespace Setup

variable (c : Setup A)

/-- To physical labels for the lens. -/
def out (a : Space A) : Coord A :=
  c.len • ((fun i => a i.castSucc), a 3)

def into (u : Coord A) : Space A :=
  c.len⁻¹ • ![u.1 0, u.1 1, u.1 2, u.2]

def awakeVal : A := if c.awake then 1 else 0

/-- Optical phase in physical units. -/
def phase (o : Ops A) (l : Launch A) : A :=
  l 0 - c.mount.b * l 1 -
    c.len * (o.sqrt (1 - c.mount.b ^ 2) * o.sqrt (1000 ^ 2 + (l 2 / c.len)^2))

variable (o : Ops A) (g : Load A) (f : Charting A)

/-- Belt version of canvas. -/
def canvas (a : Space A) : A :=
  c.awakeVal * c.mount.canvas o a * g.wall (f.trail a)

/-- Belt version of light. -/
def light (a : Space A) : A :=
  c.awakeVal * c.mount.light o a * g.wallLight (f.trail a)

def chart : Chart A where
  pos u := c.port (f.trail (c.into u))
  back i x := c.out (f.back (c.scan i x))
  share := c.share
  light u := c.light o g f (c.into u)
  pad x := ∑ i, c.share i x * c.light o g f (f.back (c.scan i x))

def make : Shot A where
  g := g.g
  tau := c.tau
  port := 1 / 10 ^ 9
  chart := c.chart o g f
  ink u := c.mount.ink o (c.into u)
  tile := 0
  shine l := c.awakeVal * c.mount.shine o (l 2 / c.len)
  canvas u := c.canvas o g f (c.into u)
  hinge u := c.mount.hinge o (u.2 / c.len)
  plus u := c.mount.gate o (u.2 / c.len)
  minus u := c.mount.gate o (-(u.2 / c.len))
  knit l i := c.diag i * l i
  fine l := c.fine ⬝ᵥ l

  q _ := Matrix.single 0 0 1
  p _ := Matrix.single 1 1 (-c.len)
  u _ := c.phase o
  hit _ u := c.port (f.trail (c.into u))

end Setup

/-! ### Pulling the metric -/

namespace Setup

/-- Normalized port Jacobian. -/
def J [Zoom] (c : Setup K) (U : Space K) : Square K :=
  c.len⁻¹ • jac c.port U

def metric [Zoom] (c : Setup K) (g : Load K) (U : Space K) : Square K :=
  (c.J U)ᵀ * g.g (c.port U) * c.J U

def rawJ (c : Setup ℝ) (U : Space ℝ) : Square ℝ :=
  c.len⁻¹ • Matrix.of fun i j => Render.difZ c.tau c.port U (Pi.single j 1) i

def rawMetric (c : Setup ℝ) (g : Load ℝ) (U : Space ℝ) : Square ℝ :=
  (c.rawJ U)ᵀ * g.g (c.port U) * c.rawJ U

def path [Zoom] (c : Setup K) (g : Load K) : Charting K :=
  tool.sim c.mount (c.metric g)

def rawPath (c : Setup ℝ) (g : Load ℝ) : Charting ℝ :=
  tool.real c.tau c.mount (c.rawMetric g)

/-- Shot from loaded setup. -/
def shot [Zoom] (c : Setup K) (g : Load K) : Shot K :=
  c.make ops g (c.path g)

def raw (c : Setup ℝ) (g : Load ℝ) : Shot ℝ :=
  c.make rawOps g (c.rawPath g)

end Setup

/-! ## Conditions -/

variable [Zoom] {ρ : Type}
local notation "V" => (ρ → K)

structure Setup.Renders (c : Setup K) (C : Hy (Setup ℝ)) : Prop where
  mount : c.mount.Renders C.mount
  len : Reads c.len C.len
  awake : Ev (C.awake = c.awake)
  port : Models c.port C.port
  scan (i) : Models (c.scan i) (C.scan i)
  share (i) : Models (c.share i) (C.share i)
  tau : Reads c.tau C.tau
  diag : Reads c.diag C.diag
  fine : Reads c.fine C.fine

structure Load.Renders (g : Load K) (G : Hy (Load ℝ)) : Prop where
  metric : Models g.g G.g
  wall : Models g.wall G.wall
  wallLight : Models g.wallLight G.wallLight

/-- Geometry-only inputs (no wall, pitch or gear requirements).
Just the numeric/slice and rate parts of warmth are needed; width
of the belt metric can be derived by chain rule. -/
structure WarmInput (w : ℝ) (ε : K) (c : Setup K) (g : V → Load K) : Prop where
  bounds : WarmBounds w ε c.mount (fun v => c.metric (g v))
  len_pos : 0 < c.len
  len : c.len ≤ 0.1
  len_low : Low w c.len
  port : UniformZ w c.port
  J {U} : mer U ≤ 5 → Price 0 (c.J U)
  det {U} : mer U ≤ 5 → Low 0 (c.J U).det
  metric : UniformZ w (fun z : V × Space K => (g z.1).g z.2)
  symm (v x) : ((g v).g x).IsSymm
  price (v x) : Price 0 ((g v).g x)

/-- Deck translations `z ∈ D`; inverse sheet requirements.
These let us use redundant coordinates even with unwrapped phases. -/
structure Port (w : ℝ) (D : Set K) (c : Setup K) : Prop where
  sub {z z'} : z ∈ D → z' ∈ D → z - z' ∈ D
  scan (i) : UniformZ w (c.scan i)
  scan_rate (i x h) : Price 0 h → Price (-w) (difZ (c.scan i) x h)
  share (i) : UniformZ w (c.share i)
  range (i x) : c.share i x ∈ Set.Icc 0 1
  total {U} : mer U ≤ 3 → ∑ i, c.share i (c.port U) = 1
  deck {z} : z ∈ D → ∀ U, c.port (U + shift 0 z) = c.port U
  recover {U i} : mer U ≤ 3 → 0 < c.share i (c.port U) →
    ∃ z ∈ D, c.scan i (c.port U) = U + shift 0 z
  port_scan {i x} : mer (c.scan i x) ≤ 3 → 0 < c.share i x →
    c.port (c.scan i x) = x

/-- Ordering condition for wall decay. -/
def Leads (U V' : Space K) : Prop :=
  mer U ≤ 3 ∧ mer V' ≤ 3 ∧ |U 3| ≤ 0.78 ∧ |V' 2| ≤ 2 ∧
    U 2 ∈ Set.uIcc 0 (V' 2) ∧ |U 3 - V' 3| ≤ |U 2 - V' 2| / 100 ∧
    |U 0 - V' 0| ≤ 2 * |U 2 - V' 2| ∧ |U 1 - V' 1| ≤ 2 * |U 2 - V' 2|

structure Wall (D : Set K) (g : Load K) : Prop where
  wall (U) : g.wall U ∈ Set.Icc 0 1
  wallLight (U) : g.wallLight U ∈ Set.Icc 0 1
  light {U} : 0 < g.wall U → g.wallLight U = 1
  plateau {U} : mer U ≤ 0.85 → g.wall U = 1
  decay {U U'} : Leads U U' → g.wall U' ≤ g.wall U
  wall_deck {z} : z ∈ D → ∀ U, g.wall (U + shift 0 z) = g.wall U
  light_deck {z} : z ∈ D → ∀ U, g.wallLight (U + shift 0 z) = g.wallLight U

/-- Additional shot tests on ingredients. Wall widths allowed to be
more expensive than ray geometry itself. -/
structure Fit (w : ℝ) (D : Set K) (c : Setup K) (g : V → Load K) (r : Gear) : Prop where
  port : Port w D c
  wallSlice (v) : Wall D (g v)
  wall : UniformZ (r.b / 2) (fun z : V × Space K => (g z.1).wall z.2)
  wallLight : UniformZ (r.b / 2) (fun z : V × Space K => (g z.1).wallLight z.2)
  valid : r.Valid
  tiled : r.tiled = false
  room : 10 ^ 210 * w ≤ r.b

  tau_pos : 0 < c.tau
  tau : ExactPrice r.pitch c.tau
  diag (i) : ExactPrice (-r.stitch) (c.diag i)
  fine : Price (-r.b) c.fine
  mesh_deck {z} : z ∈ D → IntK (c.diag 1 * (c.len * z))
  mask_deck {z} : z ∈ D → IntK ((c.fine 1 - r.ratio * c.mount.b) * (c.len * z))

/-! ## Flat screen -/

namespace Mount
variable (m : Mount K)

/-- Flat Y-screen scale. -/
def scale (a : Space K) : K :=
  let r := radius (a 2)
  (1000 / r) * (1 + a 3 * m.speed / r)

/-- Projection onto the first screen direction. -/
def proj (a : Space K) : K := -m.b * a 2 / radius (a 2)

/-- Flat Gram in the adapted screen basis. -/
def gram (a : Space K) : Wing.M2 :=
  !![m.speed ^ 2, m.speed * m.proj a;
     m.speed * m.proj a, m.proj a ^ 2 + m.scale a ^ 2]

def dotScale (a : Space K) : K := 1000 * m.speed / radius (a 2) ^ 2

/-- Its dimensionless σ derivative. -/
def dotGram (a : Space K) : Wing.M2 :=
  Matrix.single 1 1 (2 * m.scale a * m.dotScale a)

def charge (a : Space K) : K :=
  (m.proj a ^ 2 + m.scale a ^ 2) / (2 * m.speed ^ 2 * m.scale a ^ 2)

def rate (a : Space K) : K :=
  (m.speed ^ 2 * (2 * m.scale a * m.dotScale a)) /
    (m.proj a ^ 2 + m.scale a ^ 2) ^ 2

end Mount

/-! ## Construction guarantees -/

/-- Adapted tangent for a screen index (using launch optical coordinates
to adjust time). -/
def tangent (m : Mount K) (x : Space K → Space K) (a : Space K) (i : Fin 2) : Space K :=
  pd (Wing.ys i) x a - m.opt a (Wing.ys i) • pd 0 x a

def screen (m : Mount K) (γ : Metric K) (x : Space K → Space K) (a : Space K) : Wing.M2 :=
  Matrix.of fun i j => tangent m x a i ⬝ᵥ (γ (x a) *ᵥ tangent m x a j)

/-- Belt formulas for Lens quantities at a physical label. -/
structure Formulas (c : Setup K) (g : Load K) (μ : K) (a : Space K) : Prop where
  optic : (c.shot g).opt μ (c.out a) = c.mount.opt a
  position_jac : (c.shot g).jac μ (c.out a) =
    c.J ((c.path g).trail a) * jac (c.path g).trail a
  core : (c.shot g).core (c.out a) = (c.shot g).jac μ (c.out a)
  screen_eq : (c.shot g).screen μ (c.out a) =
    screen c.mount (c.metric g) (c.path g).trail a

/-- Screen and torque estimates where following true rays. -/
structure Estimates (ε : K) (c : Setup K) (g : Load K) (a : Space K) : Prop where
  dual (μ) : (c.shot g).Dual μ (c.out a)
  det : ((c.shot g).screen 0 (c.out a)).det ∈ Set.Icc 0.9 1.1
  diagonal : (c.shot g).screen 0 (c.out a) 0 0 ∈ Set.Icc 0.9 1.1
  charge : (c.shot g).charge (c.out a) ∈ Set.Icc 0.4 0.6
  tilt : (c.shot g).tilt (c.out a) ∈ Set.Icc (-1) 1
  rate : (c.shot g).rate (c.out a) ∈ Set.Icc 0.001 0.004
  near : size ((c.shot g).screen 0 (c.out a) - c.mount.gram a) ≤ ε ^ 10
  near_deriv :
    size (pd 3 (fun u => (c.shot g).screen 0 (c.out u)) a - c.mount.dotGram a) ≤ ε ^ 10
  near_charge : |(c.shot g).charge (c.out a) - c.mount.charge a| ≤ ε ^ 10
  near_rate : |(c.shot g).rate (c.out a) - c.mount.rate a| ≤ ε ^ 10

/-- Width for the Lens fee. -/
def fee (w : ℝ) : ℝ := 10 ^ 100 * w

structure Valid (w : ℝ) (c : Setup K) (g : V → Load K) (r : Gear) : Prop where
  quality : Shot.Quality (fee w) r (fun v => c.shot (g v))
  sharp : Chart.Quality r.b 0 (fun v => (c.shot (g v)).chart)
  footprint (v) {a} : 0 < (c.shot (g v)).ink a → c.mount.Line (c.into a)

  renders (v) {C G} : c.Renders C → (g v).Renders G →
    Shot.Renders (fee w) (c.shot (g v)) (C.raw G)

/-- For warm geometric inputs we can use the positioning tool;
we have screen estimates. Additionally, with fee allowance and
walling and deck tests, we have shot quality. -/
structure Guarantees (w : ℝ) (ε : K) (c : Setup K) (g : V → Load K) : Prop where
  warm : Warm w ε c.mount (fun v => c.metric (g v))
  works : Charting.Works tool w ε c.mount (fun v => c.metric (g v))
  path : Charting.Law w ε c.mount (fun v => c.metric (g v)) (fun v => c.path (g v))
  formulas (v μ a) : Formulas c (g v) μ a
  estimates (v) {a} : c.mount.Line a → Estimates ε c (g v) a
  valid {D r} : Fit w D c g r → Valid w c g r

/-- Sufficient real threshold. -/
def GoodCut (d : ℝ) : Prop :=
  0 < d ∧ d ≤ tool.cut ∧
    ∀ [Zoom] {ρ : Type} [Finite ρ] {w ε} {c : Setup K} {g : (ρ → K) → Load K},
      WarmInput w ε c g → ε ≤ K.real d → Guarantees w ε c g

@[no_expose] def cutoffValue : ℝ := Classical.epsilon GoodCut

end Bow
end

/-- Contract for warm beam construction. -/
class Keel : Prop where
  threshold : ∃ d, Bow.GoodCut d

namespace Bow

theorem cutoff_good [Keel] : GoodCut cutoffValue :=
  Classical.epsilon_spec Keel.threshold

end Bow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
