module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Roll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ore

/-!
# Coordinatizing a family of loops

Working in a zoom. Here we separate out the mostly elementary geometry
of making the charts from the geodesic equations, normal equations,
etc.

A `Roll` is supplied with the positions in a neighborhood of a standard
pitch. We require them to be close to standard circles in first derivatives
as well as values. We then get coordinates from the pitch and angle, and
in particular an extension to the global clipped pitch. The further maps
that involve the normal coordinate will be Gaussian when used with the
equations, but here we are mainly concerned with estimating and inverting
them as changes of coordinates.

Several domains of use are smaller than strictly needed: this gives room
when using estimates for derivatives, and also simplifies transfer from
one zoom to another.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc ZoomCalc.Cart
open scoped Matrix

/-- The pp fiber basis in physical time and longitude. -/
def Boost.axes {R : Type} [Zero R] (b : Boost R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of (vec2 (vec2 b.ut 0) (vec2 b.uz b.vz))

/-- Reading boost parameters. -/
structure Boost.Link [Zoom] (b : Boost K) (c : Hy (Boost ℝ)) : Prop where
  ut : Reads b.ut c.ut
  uz : Reads b.uz c.uz
  vz : Reads b.vz c.vz

namespace Quay

/-- Standard reference pitch and half-width for pitch range. -/
structure Pin where
  P : ℝ
  W : ℝ

namespace Pin

variable [Zoom] (u : Pin)

def ref : K := K.real u.P
def wide : K := K.real u.W

/-- Full input domain for pitch and normal. -/
def Room (p n : K) : Prop :=
  |p - u.ref| < 100 * u.wide ∧ |n| < 100 * u.wide

def strip : Set (KV 3) := {x | u.Room (x 0) (x 1)}

def RoomR (p n : ℝ) : Prop :=
  |p - u.P| < 100 * u.W ∧ |n| < 100 * u.W

/-- Output chart domain (slightly bigger than the band). -/
def Range (p : K) : Prop := |p - u.ref| < 1.2 * u.wide

def band : Set (KV 4) := {q | u.Range (q 2)}
def tube (b : Spine K) : Set (KV 4) := {X | u.Range (b.pitch X)}

/-- Output normal coordinate domain. -/
def Small (p n : K) : Prop :=
  |p - u.ref| < u.wide / 4 ∧ |n| < u.wide / 4

def cabin : Set (K × KV 4) :=
  {x | u.Small x.1 (x.2 2)}

end Pin

variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom]

/-- Setting of scales (w a width cost, zoom-relative). -/
structure Rig (u : Pin) (a : Belt) (b : Spine K) (w : ℝ) : Prop where
  sizes : b.Sizes w
  prices : ∃ t, a.mag.Valid t ∧ t * DVal ≤ w
  len : b.len = a.len
  orient : b.orient = if a.lane = .main then -1 else 1
  depth : b.a = if a.lane = .main then a.mag.pow (1.9 * hVal) else 1
  near : b.near = a.mag.h ^ 4
  tiny : 0 < u.W ∧ u.W < 1 / 10^10
  wide : b.wide = u.wide
  center : |b.p₀ - u.ref| < u.wide / 100

/-- Good loop position and regularity, on the larger domain `Room`. -/
structure Follows (u : Pin) (a : Belt) (b : Spine K) (r : Roll K) (w : ℝ) : Prop where
  reg (f) : Rate w u.strip (r.val f)
  loops {p n} : u.Room p n → ∀ d, Turn d → r.Loops p n d
  rev {p n} : u.Room p n → r.Reversible p n

  box {p n} (s) : u.Room p n → r.z p n s ∈ a.box
  pos {p n} (s) : u.Room p n → size (r.z p n s - circle s) ≤ 1 / 10^7
  posP {p n} (s) : u.Room p n →
    size (difZ (r.z · n s) p 1 + b.orient • circle s) ≤ 1 / 10^7
  posN {p n} (s) : u.Room p n →
    size (difZ (r.z p · s) n 1 - b.orient • circle s) ≤ 1 / 10^7
  posT {p n} (s) : u.Room p n →
    size (difZ (r.z p n) s 1 - tangent s) ≤ 1 / 10^7
  private_loop (h : a.lane ≠ .main) {p} (s) : u.Room p 0 →
    size (difZ (fun t => difZ (r.z p 0) t 1) s 1 + circle s) ≤ 1 / 10^7

/-- Agreement on this input domain. -/
structure Link (u : Pin) (r : Roll K) (r' : Hy (Roll ℝ)) : Prop where
  val (f) : ModelsOn (r.val f) (r'.val f) u.strip
  tame (f) : TameZ (r'.val f) u.strip
  symmetry : Ev (∀ p n, u.RoomR p n →
    r'.Loops p n (2*Real.pi) ∧ r'.Reversible p n)

/-! ## Chart guarantees -/

/-- Properties of a Gaussian chart not involving the metric. -/
structure NormalMap (b : Spine K) (w : ℝ) : Prop where
  into {p z} : (p,z) ∈ b.gdom → b.gauss p z ∈ b.band
  ungauss_gauss {p z} : (p,z) ∈ b.gdom → b.ungauss p (b.gauss p z) = z
  gauss_ungauss {p q} : (p,q) ∈ b.udom → b.gauss p (b.ungauss p q) = q
  gauss_slide {p z} : (p,z) ∈ b.gdom → ∀ t r,
    b.gauss p (slide t r z) = slide t r (b.gauss p z)
  gauss_flip {p z} : (p,z) ∈ b.gdom → b.gauss p (flip z) = flip (b.gauss p z)
  gauss_deck {p z v} : (p,z) ∈ b.gdom → Deck v → b.gauss p (z+v) = b.gauss p z + v
  gauss_n {p z} : (p,z) ∈ b.gdom →
    |b.gauss p z 2 - (p - z 2)| ≤ |z 2| / 10
  ungauss_n {p q} : (p,q) ∈ b.udom →
    |b.ungauss p q 2 - (p - q 2)| ≤ |p - q 2| / 10
  gauss_s {p z} : (p,z) ∈ b.gdom → |b.gauss p z 3 - z 3| ≤ |z 2|
  gauss_reg : ShiftRate w b.gdom (Function.uncurry b.gauss)
  ungauss_reg : ShiftRate w b.udom (Function.uncurry b.ungauss)
  gauss_shift {p z} : (p,z) ∈ b.gdom → Price (-w) (b.gauss p z - z)
  ungauss_shift {p q} : (p,q) ∈ b.udom → Price (-w) (b.ungauss p q - q)
  gauss_det {p z} : (p,z) ∈ b.gdom → (jac (b.gauss p) z).det ≠ 0

/-- Chart output specification. Besides regularity and estimates,
we want to know explicitly what meridian coordinates we get on
applying the maps. -/
structure Housing (u : Pin) (a : Belt) (b : Spine K) (r : Roll K) (w : ℝ) : Prop where
  position : b.Position a
  charted : b.Charted w
  normal : NormalMap b w

  chart {q} : q ∈ u.band →
    b.chart q = a.send (q 0) (q 1) (r.z (q 2) 0 (q 3))
  pose {p} (s) : u.Range p → b.pose a p s = r.z p 0 s
  pitch_chart {q} : q ∈ u.band → b.pitch (b.chart q) = q 2

  into {p z} : (p,z) ∈ u.cabin →
    b.gauss p z ∈ b.band
  fiber {p z} : (p,z) ∈ u.cabin →
    top2 (b.gauss p z) =
    top2 z + b.boost.axes *ᵥ top2 (r.pos p (z 2) (z 3))
  position_g {p z} : (p,z) ∈ u.cabin →
    r.z (b.gauss p z 2) 0 (b.gauss p z 3) = r.z p (z 2) (z 3)

  chart_ext : ShiftRate w u.band b.chart
  pitch_ext : Rate w (u.tube b) b.pitch
  gauss_ext : ShiftRate w u.cabin (Function.uncurry b.gauss)

end Quay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
