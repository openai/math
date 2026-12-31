module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Picture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate

/-!
# Optical geometry in one chord sector

Vocabularly for ADS dann (also bchirp). This is the elementary,
untiled pencil: near a meridional tangency we use a whole Rosen
chart. We can take the eikonal itself as first label, choosing the
patch on a *section* Y = constant. The pocket depth there, the "crest",
is approximately the vertex depth but we use the section for all exact
markers.

Here one center y, one pitch coefficient k, over the zoom field. We use
two scales of domain.

* A neighborhood at a broad (still infinitesimal) scale, on which to
  have a chart, inverse, and chirp with carefully prepared rates.
* A short, anisotropic window: scale ℓ along the ray, ℓ² in depth.
  On it the ray has approximately parabolic depth profile, and one
  also sees the pitch after basis rescaling.

These data, matrix laws and cost claims are formulated in pocket units.
We also specify a renderer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL
open scoped Matrix

/-- One sector: launch chart and chirp data. The changing metric
along the ray is recovered from the Jacobian, but we include two
rate values for warp construction. -/
structure Chord (R : Type) where
  bz : R
  by' : R
  bx : R
  q : R
  θ : R
  pos : Coord R → Vec R
  back : Vec R → Coord R
  /-- Affine parameter from launch label and target Y-coordinate. -/
  atY : Coord R → R
  w : Coord R → Matrix (Fin 2) (Fin 2) R
  pol : Coord R → Matrix (Fin 2) (Fin 2) R
  /-- Proxy coordinate τ = (slope) × L, with L = 1000 ℓ.
  Prepared to vanish at the central launch point and have rate near 1. -/
  τ : Coord R → R
  dτ : Coord R → R
  /-- Half the trace of the inverse screen metric. -/
  ht : Coord R → R

namespace Chord
variable {R : Type} [Field R] (c : Chord R)

def tilt : Matrix (Fin 2) (Fin 2) R :=
  !![c.bz, c.by'; 0, c.bx]

def crest (y : R) (l : Launch R) : R :=
  (l 2 - y) / c.bx

def vertex (y χ : R) (l : Launch R) : Vec R :=
  let x := c.crest y l
  let z := (l 1 - c.by' * x) / c.bz
  ![l 0 - c.q * z - c.θ * x - x ^ 2 / (2 * χ), z, x, y]

def label (y χ : R) (u : Vec R) : Launch R :=
  ![u 0 + c.q * u 1 + c.θ * u 2 + u 2 ^ 2 / (2 * χ),
    c.bz * u 1 + c.by' * u 2, y + c.bx * u 2]

def shift (t z : R) : Launch R := ![t + c.q * z, c.bz * z, 0]

def slide (t z : R) (a : Coord R) : Coord R :=
  (a.1 + c.shift t z, a.2)

end Chord

variable [Zoom]

/-! ## Windows -/

namespace Pattern

variable (p : Pattern)

def broad : ℝ := 1e4 * p.buffer

/-- Broad launch-label region. -/
def labels (y : K) : Set (Launch K) :=
  {l | High p.broad (l 2 - y)}

def window (y : K) : Set (Coord K) :=
  {a | a.1 ∈ p.labels y ∧ High p.broad a.2}

def region (y : K) : Set (Vec K) :=
  {u | High p.broad (u 2) ∧ High p.broad (u 3 - y)}

def targets (y : K) : Set (Coord K) :=
  {a | a.1 ∈ p.labels y ∧ High p.broad (a.2 - y)}

/-- Short launch-label region. -/
def pure (y : K) (l : Launch K) : Prop := Price (2 * p.fee) (l 2 - y)

def wavy (y : K) (a : Coord K) : Prop := p.pure y a.1 ∧ Price p.fee a.2

def short (y : K) (u : Vec K) : Prop :=
  Price (2 * p.fee) (u 2) ∧ Price p.fee (u 3 - y)

namespace Valid
variable {p : Pattern} {y : K} (h : p.Valid)
include h

theorem broad_pos : 0 < p.broad := mul_pos (by norm_num) h.buffer_pos

theorem broad_lt_pitch : p.broad < p.pitch := by
  unfold broad
  linarith only [h.room_ge, h.pitch_ge, h.buffer_pos]

theorem broad_lt_fee : p.broad < p.fee :=
  h.broad_lt_pitch.trans (by linarith only [h.pitch_pos, h.fee_ge])

theorem broad_lt_two : p.broad < 2 * p.fee := by
  linarith only [h.broad_lt_fee, h.fee_pos]

theorem labels {l} (hl : p.pure y l) : l ∈ p.labels y :=
  ⟨_, h.broad_lt_two, hl⟩

theorem window {a} (ha : p.wavy y a) : a ∈ p.window y :=
  ⟨h.labels ha.1, _, h.broad_lt_fee, ha.2⟩

theorem region {u} (hu : p.short y u) : u ∈ p.region y :=
  ⟨⟨_, h.broad_lt_two, hu.1⟩, _, h.broad_lt_fee, hu.2⟩

end Valid

/-- Metric at the central point. -/
def centerMetric (y : K) : Mat K := p.b.gPocket ![0, 0, 0, y]

/-- Tangent and central velocity. Pitch k × π. -/
def start (y k : K) : Vec K :=
  forward (p.centerMetric y) false (k * p.d.pi)

end Pattern

namespace Chord

/-! ## Pose notation -/

def jac (c : Chord K) (a : Coord K) : Mat K :=
  Matrix.of fun i j => difZ c.pos a (Wing.unit j) i

def vel (c : Chord K) (a : Coord K) : Vec K := difZ c.pos a (0, 1)

def phase (c : Chord K) (u : Vec K) : K := (c.back u).1 0

def vec (a : Coord K) : Vec K := ![a.1 0, a.1 1, a.1 2, a.2]

def readJac (c : Chord K) (u : Vec K) : Mat K :=
  T.Glide.jac (vec ∘ c.back) u

def metric (c : Chord K) (p : Pattern) (a : Coord K) : Mat K :=
  (c.jac a)ᵀ * p.b.gPocket (c.pos a) * c.jac a

def screen (c : Chord K) (p : Pattern) (a : Coord K) : KMat 2 2 :=
  (c.metric p a).submatrix Wing.ys Wing.ys

/-- Pitch measurement: coordinate-label Jacobian on the meridian null frame,
in rescaled bases on both sides. -/
def yaw (c : Chord K) (p : Pattern) (u : Vec K) : Mat K :=
  let π := p.d.pi
  Matrix.diagonal ![(π ^ 2)⁻¹, π⁻¹, π⁻¹, 1] *
    (c.readJac u * frame (p.b.gPocket u) false) *
    Matrix.diagonal ![1, π ^ 2, π, π]

def yawModel (k : K) : Mat K :=
  !![k^2/2, 1, k, 0; k, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0]

/-! ## Chord laws

Separate sub-predicates for windows and different estimates. -/

structure Center (c : Chord K) (p : Pattern) (y k : K) : Prop where
  bz : c.bz ∈ Set.Icc 0.99 1.01
  bx : c.bx ∈ Set.Icc 0.99 1.01
  by_sm : |c.by'| ≤ 0.01
  θ : c.θ = heading (p.centerMetric y) false (k * p.d.pi) 2
  q : c.q = k * p.d.pi * K.sqrt (p.centerMetric y 1 1)
  center_velocity : c.vel (pivot y, 0) = p.start y k
  center_screen : c.screen p (pivot y, 0) = 1
  center_pol : c.pol (pivot y, 0) = 1
  center_τ : c.τ (pivot y, 0) = 0

structure Charted (c : Chord K) (p : Pattern) (y : K) : Prop where
  pos_rate : Adapted p.broad (p.window y) c.pos
  back_rate : Adapted p.broad (p.region y) c.back
  atY_rate : Adapted p.broad (p.targets y) c.atY

  launch {l} : l ∈ p.labels y → c.pos (l, 0) = c.vertex y p.d.χ l
  label {u} : u ∈ p.region y → u 3 = y → c.back u = (c.label y p.d.χ u, 0)
  region {a} : a ∈ p.window y → c.pos a ∈ p.region y
  window {u} : u ∈ p.region y → c.back u ∈ p.window y
  back_pos {a} : a ∈ p.window y → c.back (c.pos a) = a
  pos_back {u} : u ∈ p.region y → c.pos (c.back u) = u
  atY_pos {a} : a ∈ p.window y → c.atY (a.1, c.pos a 3) = a.2
  high_atY {a} : a ∈ p.targets y → High p.broad (c.atY a)
  pos_atY {a} : a ∈ p.targets y → c.pos (a.1, c.atY a) 3 = a.2

  jac {a} : a ∈ p.window y → Price 0 (c.jac a)
  readJac {u} : u ∈ p.region y → Price 0 (c.readJac u)
  inverse {a} : a ∈ p.window y → c.readJac (c.pos a) * c.jac a = 1

structure Slides (c : Chord K) (p : Pattern) (y : K) : Prop where
  pos_slide {a} : a ∈ p.window y → ∀ t z, c.pos (c.slide t z a) = T.Glide.slide t z (c.pos a)
  back_slide {u} : u ∈ p.region y → ∀ t z, c.back (T.Glide.slide t z u) = c.slide t z (c.back u)
  atY_slide {a} : a ∈ p.targets y → ∀ t z, c.atY (c.slide t z a) = c.atY a
  w_slide {a} : a ∈ p.window y → ∀ t z, c.w (c.slide t z a) = c.w a
  pol_slide {a} : a ∈ p.window y → ∀ t z, c.pol (c.slide t z a) = c.pol a
  τ_slide {a} : a ∈ p.window y → ∀ t z, c.τ (c.slide t z a) = c.τ a
  dτ_slide {a} : a ∈ p.window y → ∀ t z, c.dτ (c.slide t z a) = c.dτ a
  ht_slide {a} : a ∈ p.window y → ∀ t z, c.ht (c.slide t z a) = c.ht a

structure Optic (c : Chord K) (p : Pattern) (y : K) : Prop where
  rosen {a} : a ∈ p.window y → ∀ i, c.metric p a 3 i = if i = 0 then -1 else 0
  screen {a} : a ∈ p.window y → Price 0 (c.screen p a)
  screen_inv {a} : a ∈ p.window y → Price 0 (c.screen p a)⁻¹
  time {a} : a ∈ p.window y → (p.b.gPocket (c.pos a) *ᵥ c.vel a) 0 = -1
  axial {a} : a ∈ p.window y → (p.b.gPocket (c.pos a) *ᵥ c.vel a) 1 = -c.q

  w_rate : Adapted p.broad (p.window y) c.w
  w_zero {l} : l ∈ p.labels y → c.w (l, 0) = 0
  w_symm {a} : a ∈ p.window y → (c.w a).IsSymm
  w {a} : a ∈ p.window y → Price 0 (c.w a)
  dif_w {a} : a ∈ p.window y →
    difZ c.w a (0, 1) = (1/2 : K) • (c.screen p a)⁻¹

  pol_rate : Adapted p.broad (p.window y) c.pol
  pol {a} : a ∈ p.window y → Price 0 (c.pol a)
  ortho {a} : a ∈ p.window y → (c.pol a)ᵀ * c.screen p a * c.pol a = 1
  dif_pol {a} : a ∈ p.window y →
    difZ c.pol a (0, 1) = (-1/2 : K) •
      ((c.screen p a)⁻¹ * difZ (c.screen p) a (0, 1) * c.pol a)

structure Ready (c : Chord K) (p : Pattern) (y : K) : Prop where
  τ_rate : Adapted p.broad (p.window y) c.τ
  dτ_rate : Adapted p.broad (p.window y) c.dτ
  ht_rate : Adapted p.broad (p.window y) c.ht

  τ {a} : a ∈ p.window y →
    let G := (c.screen p a)⁻¹
    c.τ a = p.d.χ * ((G 1 1 - G 0 0) / (G 0 0 + G 1 1))
  ht {a} : a ∈ p.window y →
    let G := (c.screen p a)⁻¹
    c.ht a = (G 0 0 + G 1 1) / 2
  dτ {a} : a ∈ p.window y → difZ c.τ a (0, 1) = c.dτ a

  τ_price {a} : a ∈ p.window y → Price 0 (c.τ a)
  ht_bound {a} : a ∈ p.window y → c.ht a ∈ Set.Icc 0.99 1.01
  dτ_bound {a} : a ∈ p.window y → c.dτ a ∈ Set.Icc 0.95 1.05

/-- Difference estimate with relative error at a price. -/
def Rel (fee : ℝ) (x step : K) : Prop :=
  ∃ e, Price fee e ∧ x = e * step

/-- Y coordinate. -/
def Y (c : Chord K) (a : Coord K) : K := c.pos a 3

/-- Defect from parabolic depth. -/
def defect (c : Chord K) (p : Pattern) (y : K) (a : Coord K) : K :=
  c.pos a 2 - c.crest y a.1 + bend p.b y * (c.Y a - y)^2

structure Shape (c : Chord K) (p : Pattern) (y k : K) : Prop where
  short {a} : p.wavy y a → p.short y (c.pos a)
  wavy {u} : p.short y u → p.wavy y (c.back u)
  price_atY {l z} : p.pure y l → Price p.fee (z - y) → Price p.fee (c.atY (l, z))
  yaw {u} : p.short y u → Price (0.5 * p.pitch) (c.yaw p u - yawModel k)
  velocity {a} : p.wavy y a → Price p.buffer (c.vel a - p.start y k)
  τ_short {a} : p.wavy y a →
    Price (p.fee + p.buffer) (c.τ a - c.dτ (pivot y, 0) * a.2)
  sec {a b} : p.wavy y a → p.wavy y b → a.1 = b.1 →
    Rel p.buffer ((c.Y b - c.Y a) - p.start y k 3 * (b.2 - a.2)) (b.2 - a.2)
  depth {a} : p.wavy y a →
    Price (p.fee + p.buffer)
      (c.vel a 2 + 2 * bend p.b y * (c.Y a - y) * c.vel a 3)
  parabola {a b} : p.wavy y a → p.wavy y b → a.1 = b.1 →
    Rel (p.fee + p.buffer) (c.defect p y b - c.defect p y a) (c.Y b - c.Y a)

/-- Combined certificate. -/
structure Safe (c : Chord K) (p : Pattern) (y k : K) : Prop extends
    Center c p y k, Charted c p y, Slides c p y, Optic c p y,
    Ready c p y, Shape c p y k

structure Renders (c : Chord K) (p : Pattern) (y : K) (r : Hy (Chord ℝ)) : Prop where
  bz : Reads c.bz r.bz
  by' : Reads c.by' r.by'
  bx : Reads c.bx r.bx
  q : Reads c.q r.q
  θ : Reads c.θ r.θ
  pos : ModelsOn c.pos r.pos (p.window y)
  back : ModelsOn c.back r.back (p.region y)
  atY : ModelsOn c.atY r.atY (p.targets y)
  w : ModelsOn c.w r.w (p.window y)
  pol : ModelsOn c.pol r.pol (p.window y)
  τ : ModelsOn c.τ r.τ (p.window y)
  dτ : ModelsOn c.dτ r.dτ (p.window y)
  ht : ModelsOn c.ht r.ht (p.window y)

end Chord

structure RayRenderer where
  raw : Ann ℝ → Dial ℝ → ℝ → ℝ → ℝ → Chord ℝ

def RayRenderer.Valid (m : RayRenderer) : Prop :=
  ∀ [Zoom] (p : Pattern), p.Valid → ∀ y k : K,
    p.b.Pocket (y / p.b.a) → k ∈ Set.Icc 0 5 →
    ∃ c : Chord K, c.Safe p y k ∧
      ∀ {b : Hy (Ann ℝ)} {d : Hy (Dial ℝ)} {l v j : Hy ℝ},
        p.b.Link b → Reads p.d d → Reads p.ℓ l → Reads y v → Reads k j →
        c.Renders p y (m.raw b d l v j)

class Ray : Prop where
  renderer : ∃ m : RayRenderer, m.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
