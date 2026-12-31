module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs

/-!
# Glider charts in the price calculus

Interface to the annular geometry of ADS `tglide` and `dann`. See `Ann` for
coordinates. Here we work over the zoom field.

* `Spine.Regular`: chart and metric properties, gliders,
  Gaussian charts around gliders.
* `Ann.Regular`: also depth function, near-flatness in pocket
  units, and pocket convexity.
* `Spine.Link` and `Ann.Link`: reading from real counterparts.

Not everything about a glider goes into this file! In particular we
don't yet take up the vacuum equation or its consequences for the planes.

For regularity we use one width argument (an exponent at the zoom
scale). The special constructions can have better estimates, in
particular at low derivative orders.

All spacetime metrics are (-+++).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra
open scoped Matrix

variable [Zoom]

/-! ## Some notations for stating regularity -/

/-- Lifting and holomorphic at width w. -/
structure Adapted {A B R S : Type} [Reps A R] [Reps B S]
    [Sub A] [Prices A] [Arcs A] [Arcs B]
    (w : ℝ) (U : Set A) (f : A → B) : Prop where
  lifts : LiftsOn f U
  hol : ∀ x ∈ U, Hol f (disc w x)

/-- Also controlling values. -/
structure Rate {A B R S : Type} [Reps A R] [Reps B S]
    [Sub A] [Prices A] [Prices B] [Arcs A] [Arcs B]
    (w : ℝ) (U : Set A) (f : A → B) : Prop extends Adapted w U f where
  val : ∀ x ∈ U, ∀ y ∈ disc w x, Price (-w) (f y)

/-- Version for coordinate changes, for example in unbounded time. -/
structure ShiftRate {A B R S : Type} [Reps A R] [Reps B S]
    [Sub A] [Prices A] [Prices B] [Sub B] [Arcs A] [Arcs B]
    (w : ℝ) (U : Set A) (f : A → B) : Prop extends Adapted w U f where
  diff : ∀ x ∈ U, ∀ y ∈ disc w x, High 0 (f y - f x)

/-- A positive number, with it and its inverse controlled. -/
structure Pos (w : ℝ) (x : K) : Prop where
  pos : 0 < x
  val : Price (-w) x
  inv : Price (-w) x⁻¹

/-! ## Some spacetime formulas -/

/-- Jacobian in spacetime indices. -/
def jac (F : KV 4 → KV 4) (x : KV 4) : KMat 4 4 :=
  Matrix.of fun i j => difZ (fun y => F y i) x (Pi.single j 1)

/-- Metric pullback. -/
def pull (g : KV 4 → KMat 4 4) (F : KV 4 → KV 4) (x : KV 4) : KMat 4 4 :=
  (jac F x)ᵀ * g (F x) * jac F x

/-- Pairing. -/
def pair (g : KMat 4 4) (x y : KV 4) : K := x ⬝ᵥ (g *ᵥ y)

/-- Christoffel term on a velocity (negative of free acceleration). -/
def connection (g : KV 4 → KMat 4 4) (x v : KV 4) : KV 4 :=
  (g x)⁻¹ *ᵥ (difZ g x v *ᵥ v - fun i =>
    pair (difZ g x (Pi.single i 1)) v v / 2)

/-! ## Chart notation -/

/-- Deck displacement in one angular variable. -/
def Turn (x : K) : Prop := IntK (x / (2*K.pi))

/-- Translation in the first two variables (used in several charts). -/
def slide (t z : K) (q : KV 4) : KV 4 := q + ![t, z, 0, 0]

/-- Reversal in chart coordinates or Gaussian coordinates. -/
def flip (q : KV 4) : KV 4 := ![-q 0, -q 1, q 2, -q 3]

/-- Deck displacement in (t,z,p,s). -/
def Deck (v : KV 4) : Prop := v 0 = 0 ∧ Turn (v 1) ∧ v 2 = 0 ∧ Turn (v 3)

namespace Spine

variable (b : Spine K)

/-- Metric in chart coordinates and glider units (metric divided by len²). -/
def g (q : KV 4) : KMat 4 4 :=
  (b.len ^ 2)⁻¹ • pull b.gCart b.chart q

/-- Velocity field in chart coordinates. -/
def vel (q : KV 4) : KV 4 := b.k (q 2) (q 3)

/-- Domain in Cartesian coordinates. -/
def tube : Set (KV 4) := {x | b.Wide (b.pitch x)}

/-- Domain in chart coordinates. -/
def band : Set (KV 4) := {q | b.Wide (q 2)}

/-- Joint domain for `unchart`. -/
def branches : Set ((K × K) × KV 4) := {x | b.Branch x.1 x.2}

def pitches : Set K := {p | b.Wide p}

def cyl : Set (K × K) := {x | b.Wide x.1}

/-- Domain of the Gaussian map (base pitch and Gaussian coordinates). -/
def gdom : Set (K × KV 4) := {x | b.Near x.1 ∧ |x.2 2| < b.near}

/-- Domain for the inverse. -/
def udom : Set (K × KV 4) := {x | b.Near x.1 ∧ |x.2 2 - x.1| < b.near}

/-- Metric in Gaussian coordinates and glider units. -/
def gGauss (p : K) : KV 4 → KMat 4 4 := pull b.g (b.gauss p)

/-- Glider velocity in Gaussian chart on n=0. -/
def drift (p : K) : KV 4 := ![b.τ p, b.dz p, 0, 1]

def dirY (p : K) : KV 4 := ![b.ct p, b.cz p, 0, 0]
def dirU (p : K) : KV 4 := ![0, b.cu p, 0, 0]

/-- Moving coordinates (Y,U,n,s) to Gaussian (t,z,n,s). -/
def moving (p : K) (y : KV 4) : KV 4 :=
  y 0 • b.dirY p + y 1 • b.dirU p + Pi.single 2 (y 2) + y 3 • b.drift p
def gMoving (p : K) : KV 4 → KMat 4 4 := pull (b.gGauss p) (b.moving p)

/-! ## Interface: stationary gliders -/

/-- Basic metadata bounds. -/
structure Sizes (w : ℝ) : Prop where
  width : 0 ≤ w
  wide : Pos 0 b.wide
  wide_small : b.wide ≤ 1 / 100
  near : Pos w b.near
  near_small : 10 * b.near < b.wide
  quiet : Pos w b.quiet
  quiet_small : 10 * b.quiet < b.near
  p₀ : Price 0 b.p₀
  orient : b.orient = 1 ∨ b.orient = -1
  a : Pos w b.a
  a_le : b.a ≤ 1
  a_one : b.orient = 1 → b.a = 1
  len : Pos w b.len
  len_small : b.len < 1 / 100
  red : b.red = K.sqrt 3
  ut : Pos w b.ut
  uz : Pos w b.uz
  vz : Pos w b.vz

/-- The chart and its inverse branches. The clipped pitch is globally
defined. `branch_near` gives quantitative room to work on a single branch.
-/
structure Charted (w : ℝ) : Prop where
  pitch_chart {q} : q ∈ b.band → b.pitch (b.chart q) = q 2
  onto {x} : x ∈ b.tube → ∃ q ∈ b.band, b.chart q = x
  chart_eq {q r} : q ∈ b.band → r ∈ b.band →
    (b.chart q = b.chart r ↔ Deck (q - r))
  unchart_chart {c : K × K} {q} :
    q ∈ b.band → |q 1 - c.1| < 2 → |q 3 - c.2| < 2 →
      b.unchart c (b.chart q) = q
  time {q} : q ∈ b.band → b.chart q 0 = q 0
  longitude {q} : q ∈ b.band →
    b.chart q 1 = AxK.cylrad (b.chart q) * K.cos (q 1) ∧
    b.chart q 2 = AxK.cylrad (b.chart q) * K.sin (q 1)
  locus {x} : x ∈ b.tube →
    |AxK.cylrad x - 3| < 1 / 100 ∧ |x 3| < 1 / 100
  chart_slide {q} : q ∈ b.band → ∀ t z,
    b.chart (slide t z q) = AxK.shiftT t (AxK.rot z (b.chart q))
  chart_flip {q} : q ∈ b.band → b.chart (flip q) = AxK.rev (b.chart q)
  pitch_time (t x) : b.pitch (AxK.shiftT t x) = b.pitch x
  pitch_rot (z x) : b.pitch (AxK.rot z x) = b.pitch x
  pitch_rev (x) : b.pitch (AxK.rev x) = b.pitch x
  pitch_range (x) : |b.pitch x - b.p₀| ≤ 2 * b.wide
  pitch_lip (x y : KV 4) (r : K) :
    (∀ i, |x i - y i| ≤ r) → |b.pitch x - b.pitch y| ≤ 100 * r / b.len
  branch_near {q y} (r : K) : q ∈ b.band → y ∈ b.tube →
    (∀ i, |y i - b.chart q i| ≤ r) → 100 * r < b.len →
      ∃ q' ∈ b.band, b.chart q' = y ∧ ∀ i, |q' i - q i| ≤ 100 * r / b.len
  chart_reg : ShiftRate w b.band b.chart
  unchart_reg : ShiftRate w b.branches (Function.uncurry b.unchart)
  pitch_lifts : LiftsOn b.pitch Set.univ
  pitch_reg : Rate w b.tube b.pitch
  chart_lip {q r} (d : K) : q ∈ b.band → r ∈ b.band →
    (∀ i, |q i - r i| ≤ d) → ∀ i, |b.chart q i - b.chart r i| ≤ 100 * d
  chart_det {q} : q ∈ b.band → (jac b.chart q).det ≠ 0

structure MetricOK (w : ℝ) : Prop where
  cart_symm {x} : x ∈ b.tube → (b.gCart x).IsSymm
  cart_det {x} : x ∈ b.tube → (b.gCart x).det < 0
  toric {x} : x ∈ b.tube → AxK.ToricAt b.gCart x
  rev {x} : x ∈ b.tube → AxK.ReversibleAt b.gCart x
  cart_reg : Rate w b.tube b.gCart
  cart_inv_reg : Rate w b.tube (fun x => (b.gCart x)⁻¹)
  g_reg : Rate w b.band b.g
  g_inv_reg : Rate w b.band (fun q => (b.g q)⁻¹)
  g_slide {q} : q ∈ b.band → ∀ t z, b.g (slide t z q) = b.g q
  g_deck {q v} : q ∈ b.band → Deck v → b.g (q + v) = b.g q

structure Gliders (w : ℝ) : Prop where
  null {q} : q ∈ b.band → pair (b.g q) (b.vel q) (b.vel q) = 0
  geo {q} : q ∈ b.band →
    difZ b.vel q (b.vel q) + connection b.g q (b.vel q) = 0
  momenta {q} : q ∈ b.band →
    pair (b.g q) (b.vel q) (b.dirY (q 2)) = 0 ∧
    pair (b.g q) (b.vel q) (b.dirU (q 2)) = 1
  vel_t {q} : q ∈ b.band → Pos w (b.vel q 0)
  vel_z {q} : q ∈ b.band → Pos w (b.vel q 1)
  vel_p {q} : q ∈ b.band → b.vel q 2 = 0
  vel_s {q} : q ∈ b.band → b.vel q 3 = 1
  vel_flip {q} : q ∈ b.band → b.vel (flip q) = b.vel q
  vel_deck {q v} : q ∈ b.band → Deck v → b.vel (q + v) = b.vel q
  ℓ_pos {p} : b.Wide p → 1 / 2 < b.ℓ p ∧ b.ℓ p < 2
  τ_pos {p} : b.Wide p → Pos w (b.τ p)
  dz_pos {p} : b.Wide p → Pos w (b.dz p)
  k_reg : Rate w b.cyl (Function.uncurry b.k)
  ℓ_reg : Rate w b.pitches b.ℓ
  τ_reg : Rate w b.pitches b.τ
  dz_reg : Rate w b.pitches b.dz

structure Gaussian (w : ℝ) : Prop where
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
  gauss_ξ {p z} : (p,z) ∈ b.gdom → z 2 = 0 →
    jac (b.gauss p) z 2 2 = -(b.ξ p (z 3))⁻¹
  drift_tangent {p z} : (p,z) ∈ b.gdom → z 2 = 0 →
    jac (b.gauss p) z *ᵥ b.drift p = b.vel (b.gauss p z)
  gauss_reg : ShiftRate w b.gdom (Function.uncurry b.gauss)
  ungauss_reg : ShiftRate w b.udom (Function.uncurry b.ungauss)
  gauss_shift {p z} : (p,z) ∈ b.gdom → Price (-w) (b.gauss p z - z)
  ungauss_shift {p q} : (p,q) ∈ b.udom → Price (-w) (b.ungauss p q - q)
  gauss_det {p z} : (p,z) ∈ b.gdom → (jac (b.gauss p) z).det ≠ 0
  gGauss_row {p z} : (p,z) ∈ b.gdom →
    b.gGauss p z 2 = Pi.single 2 1
  gGauss_reg : Rate w b.gdom (Function.uncurry b.gGauss)
  gGauss_inv_reg : Rate w b.gdom (fun x => (b.gGauss x.1 x.2)⁻¹)

/-- Basic stationary geometry at cost w. -/
structure Regular (w : ℝ) : Prop extends
    Sizes b w, Charted b w, MetricOK b w, Gliders b w, Gaussian b w

end Spine

/-! ## Interface: depth, pocket chart and convexity -/

namespace Ann

variable (b : Ann K)

/-- Main pocket centers in s on [0,2π]. -/
def center (i : Fin 4) : K :=
  ![b.offR, K.pi - b.offL, K.pi + b.offL, 2*K.pi - b.offR] i

/-- Launch pockets. On a private annulus, all s are allowed. -/
def Pocket (s : K) : Prop :=
  b.orient = 1 ∨ ∃ i v, Turn v ∧ |s - (b.center i + v)| < b.door

/-- Domain for the chart in pocket units. -/
def pocketBand : Set (KV 4) := {u | b.Wide (b.atDepth (u 2))}

/-- To Cartesian. -/
def pocketChart : KV 4 → KV 4 := b.chart ∘ b.pocket

/-- Metric in pocket coordinates, normalized in pocket units.
Thus, for example, the depth x is unit coordinate 2. -/
def gPocket (u : KV 4) : KMat 4 4 :=
  b.a ^ 2 • pull b.toSpine.g b.pocket u

/-- Extra properties for marked annuli. In the pocket chart the metric is
close to Minkowski. And on pockets we have controlled acceleration to the
quiet side, both ways, on meridional null tangencies. -/
structure Pockets (w : ℝ) : Prop where
  pdag : |b.pdag - b.p₀| ≤ b.quiet / 8
  door : Pos w b.door
  quiet_lt_door : b.quiet < b.door
  offR : 10 * b.door < b.offR ∧ b.offR < 1 / 100
  offL : 10 * b.door < b.offL ∧ b.offL < 1 / 100
  close {u} : u ∈ b.pocketBand → ∀ i j, |b.gPocket u i j - keta 4 i j| ≤ 1 / 10000
  convex {u : KV 4} :
    b.Near (b.atDepth (u 2)) → b.Pocket (u 3 / b.a) →
    ∀ v, pair (b.gPocket u) v v = 0 → (b.gPocket u *ᵥ v) 1 = 0 →
      v 2 = 0 → v 3 = 1 → |connection b.gPocket u v 2 - 1| ≤ 1 / 10000
  pocket_reg : Rate w b.pocketBand b.gPocket
  pocket_inv_reg : Rate w b.pocketBand (fun u => (b.gPocket u)⁻¹)
  pocket_symm {u} : u ∈ b.pocketBand → (b.gPocket u).IsSymm
  pocket_time {u} : u ∈ b.pocketBand →
    jac b.pocketChart u 0 = Pi.single 0 (b.pocketUnit * b.red)
  pocket_axis {u} : u ∈ b.pocketBand → ∀ i,
    jac b.pocketChart u i 1 = b.pocketUnit / 3 * AxK.axis (b.pocketChart u) i
  pocket_jac {u} : u ∈ b.pocketBand → ∀ i j,
    |jac b.pocketChart u i j| ≤ 2 * b.pocketUnit
  pocket_flip {u} : u ∈ b.pocketBand →
    b.pocketChart (flip u) = AxK.rev (b.pocketChart u)

structure Regular (w : ℝ) : Prop extends Spine.Regular b.toSpine w, Pockets b w

end Ann

/-! ## Weakening widths -/

variable {w v : ℝ}

theorem Pos.mono {x : K} (h : Pos w x) (e : w ≤ v) : Pos v x :=
  ⟨h.pos, h.val.mono (neg_le_neg e), h.inv.mono (neg_le_neg e)⟩

section

variable {A B R S : Type} [Reps A R] [Reps B S] [Sub A] [Prices A] [Arcs A] [Arcs B]
  {U : Set A} {f : A → B}

theorem Adapted.mono (h : Adapted w U f) (e : w ≤ v) : Adapted v U f :=
  ⟨h.lifts, fun x hx _ ha hd => h.hol x hx ha (hd.mono_right (disc_anti e))⟩

variable [Prices B]

theorem Rate.mono (h : Rate w U f) (e : w ≤ v) : Rate v U f :=
  ⟨h.toAdapted.mono e, fun x hx y hy => (h.val x hx y (disc_anti e hy)).mono (neg_le_neg e)⟩

theorem ShiftRate.mono [Sub B] (h : ShiftRate w U f) (e : w ≤ v) : ShiftRate v U f :=
  ⟨h.toAdapted.mono e, fun x hx y hy => h.diff x hx y (disc_anti e hy)⟩

end

namespace Spine

variable {b : Spine K}

theorem Sizes.mono (h : b.Sizes w) (e : w ≤ v) : b.Sizes v :=
  { h with
    width := h.width.trans e
    near := h.near.mono e
    quiet := h.quiet.mono e
    a := h.a.mono e
    len := h.len.mono e
    ut := h.ut.mono e
    uz := h.uz.mono e
    vz := h.vz.mono e }

theorem Charted.mono (h : b.Charted w) (e : w ≤ v) : b.Charted v :=
  { h with
    chart_reg := h.chart_reg.mono e
    unchart_reg := h.unchart_reg.mono e
    pitch_reg := h.pitch_reg.mono e }

theorem MetricOK.mono (h : b.MetricOK w) (e : w ≤ v) : b.MetricOK v :=
  { h with
    cart_reg := h.cart_reg.mono e
    cart_inv_reg := h.cart_inv_reg.mono e
    g_reg := h.g_reg.mono e
    g_inv_reg := h.g_inv_reg.mono e }

theorem Gliders.mono (h : b.Gliders w) (e : w ≤ v) : b.Gliders v :=
  { h with
    k_reg := h.k_reg.mono e
    ℓ_reg := h.ℓ_reg.mono e
    τ_reg := h.τ_reg.mono e
    dz_reg := h.dz_reg.mono e
    vel_t hx := (h.vel_t hx).mono e
    vel_z hx := (h.vel_z hx).mono e
    τ_pos hx := (h.τ_pos hx).mono e
    dz_pos hx := (h.dz_pos hx).mono e }

theorem Gaussian.mono (h : b.Gaussian w) (e : w ≤ v) : b.Gaussian v :=
  { h with
    gauss_reg := h.gauss_reg.mono e
    ungauss_reg := h.ungauss_reg.mono e
    gGauss_reg := h.gGauss_reg.mono e
    gGauss_inv_reg := h.gGauss_inv_reg.mono e
    gauss_shift hx := (h.gauss_shift hx).mono (neg_le_neg e)
    ungauss_shift hx := (h.ungauss_shift hx).mono (neg_le_neg e) }

theorem Regular.mono (h : b.Regular w) (e : w ≤ v) : b.Regular v :=
  ⟨h.toSizes.mono e, h.toCharted.mono e, h.toMetricOK.mono e,
    h.toGliders.mono e, h.toGaussian.mono e⟩

end Spine

namespace Ann

variable {b : Ann K}

theorem Pockets.mono (h : b.Pockets w) (e : w ≤ v) : b.Pockets v :=
  { h with
    door := h.door.mono e
    pocket_reg := h.pocket_reg.mono e
    pocket_inv_reg := h.pocket_inv_reg.mono e }

theorem Regular.mono (h : b.Regular w) (e : w ≤ v) : b.Regular v :=
  ⟨h.toRegular.mono e, h.toPockets.mono e⟩

end Ann

/-! ## Some basic uses -/

namespace Spine

variable {b : Spine K} {p : K}

theorem Sizes.quiet_near (h : b.Sizes w) (hp : b.Quiet p) : b.Near p :=
  lt_trans hp (by linarith only [h.quiet.pos, h.quiet_small])

theorem Sizes.near_wide (h : b.Sizes w) (hp : b.Near p) : b.Wide p :=
  lt_trans hp (by linarith only [h.near.pos, h.near_small])

theorem Sizes.pocketUnit_pos (h : b.Sizes w) : 0 < b.pocketUnit :=
  div_pos h.len.pos h.a.pos

theorem Sizes.red_pos (h : b.Sizes w) : 0 < b.red := by
  rw [h.red]
  exact K.sqrt_pos.mpr (by norm_num)

theorem Charted.chart_unchart {c : K × K} {x : KV 4}
    (h : b.Charted w) (hx : b.Branch c x) : b.chart (b.unchart c x) = x := by
  obtain ⟨q,hq,hz,hs,rfl⟩ := hx
  rw [h.unchart_chart hq hz hs]

theorem Charted.into {q} (h : b.Charted w) (hq : q ∈ b.band) : b.chart q ∈ b.tube :=
  show b.Wide (b.pitch (b.chart q)) from h.pitch_chart hq ▸ hq

end Spine

namespace Ann

variable {b : Ann K}

theorem Regular.unpocket_pocket (h : b.Regular w) (u : KV 4) : b.unpocket (b.pocket u) = u := by
  ext i
  fin_cases i
  · change _ * b.red / b.red / b.pocketUnit = u 0
    rw [mul_div_cancel_right₀ _ h.red_pos.ne', mul_div_cancel_right₀ _ h.pocketUnit_pos.ne']
  · change _ / 3 * 3 / b.pocketUnit = u 1
    rw [div_mul_cancel₀ _ (by norm_num), mul_div_cancel_right₀ _ h.pocketUnit_pos.ne']
  · exact b.x_atDepth h.a.pos.ne' _
  · exact div_mul_cancel₀ _ h.a.pos.ne'

theorem Regular.pocket_unpocket (h : b.Regular w) (q : KV 4) : b.pocket (b.unpocket q) = q := by
  ext i
  fin_cases i
  · change _ / b.pocketUnit * b.pocketUnit * b.red = q 0
    rw [div_mul_cancel₀ _ h.pocketUnit_pos.ne', div_mul_cancel₀ _ h.red_pos.ne']
  · change _ / b.pocketUnit * b.pocketUnit / 3 = q 1
    rw [div_mul_cancel₀ _ h.pocketUnit_pos.ne', mul_div_cancel_right₀ _ (by norm_num)]
  · exact b.atDepth_x h.a.pos.ne' _
  · exact mul_div_cancel_right₀ _ h.a.pos.ne'

end Ann

/-! ## Interface: reading -/

open Function (uncurry)

/-- Reading a spine from raw data. -/
structure Spine.Link (b : Spine K) (r : Hy (Spine ℝ)) : Prop where
  p₀ : Reads b.p₀ r.p₀
  wide : Reads b.wide r.wide
  near : Reads b.near r.near
  quiet : Reads b.quiet r.quiet
  orient : Reads b.orient r.orient
  a : Reads b.a r.a
  len : Reads b.len r.len
  red : Reads b.red r.red
  ut : Reads b.ut r.ut
  uz : Reads b.uz r.uz
  vz : Reads b.vz r.vz
  gCart : ModelsOn b.gCart r.gCart b.tube
  chart : ModelsOn b.chart r.chart b.band
  pitch : ModelsOn b.pitch r.pitch Set.univ
  ℓ : ModelsOn b.ℓ r.ℓ b.pitches
  τ : ModelsOn b.τ r.τ b.pitches
  dz : ModelsOn b.dz r.dz b.pitches
  Φ : ModelsOn b.Φ r.Φ b.pitches
  Ω : ModelsOn b.Ω r.Ω b.pitches
  unchart : ModelsOn (uncurry b.unchart) (uncurry r.unchart) b.branches
  k : ModelsOn (uncurry b.k) (uncurry r.k) b.cyl
  gauss : ModelsOn (uncurry b.gauss) (uncurry r.gauss) b.gdom
  ungauss : ModelsOn (uncurry b.ungauss) (uncurry r.ungauss) b.udom
  A : ModelsOn (uncurry b.A) (uncurry r.A) b.cyl
  B : ModelsOn (uncurry b.B) (uncurry r.B) b.cyl
  C : ModelsOn (uncurry b.C) (uncurry r.C) b.cyl
  ρ : ModelsOn (uncurry b.ρ) (uncurry r.ρ) b.cyl
  ξ : ModelsOn (uncurry b.ξ) (uncurry r.ξ) b.cyl

/-- Reading a marked annulus from raw data. -/
structure Ann.Link (b : Ann K) (r : Hy (Ann ℝ)) : Prop
    extends Spine.Link b.toSpine r.toSpine where
  pdag : Reads b.pdag r.pdag
  offR : Reads b.offR r.offR
  offL : Reads b.offL r.offL
  door : Reads b.door r.door

/-! ## Canonical choices

It helps to fix choices everywhere, not just where the charts are used. We
do this with an auxiliary reader, set to zero in non-moderate cases.
-/

section

variable {A R : Type} [Reps A R] [Zero A]

open Classical in
/-- Read a value or return zero. -/
@[no_expose] def readExt (x : Hy R) : A :=
  if h : ∃ a : A, Reads a x then h.choose else 0

omit [Zoom] in
theorem readExt_eq {x : Hy R} {a : A} (h : Reads a x) : readExt x = a := by
  have hx : ∃ a : A, Reads a x := ⟨a,h⟩
  rw [readExt, dite_eq_left hx]
  exact hx.choose_spec.uniq h

omit [Zoom] in
theorem readExt_congr {x y : Hy R} (h : Ev (x = y)) :
    (readExt x : A) = readExt y := by
  by_cases hx : ∃ a : A, Reads a x
  · obtain ⟨a,ha⟩ := hx
    exact (readExt_eq ha).trans (readExt_eq (ha.congr h)).symm
  have hy : ¬ ∃ a : A, Reads a y :=
    fun ⟨a,ha⟩ => hx ⟨a,ha.congr (h.mono Eq.symm)⟩
  rw [readExt, dite_eq_right hx, readExt, dite_eq_right hy]

end

section

variable {A B R S : Type} [Reps A R] [Reps B S] [Zero B]

def shadowExt (f : Hy (R → S)) (a : A) : B := readExt (f (rep a))

omit [Zoom] in
theorem shadowExt_congr {f g : Hy (R → S)} (h : Ev (f = g)) :
    (shadowExt f : A → B) = shadowExt g :=
  funext fun _ => readExt_congr (h.mono (congrFun · _))

end

namespace Spine

/-- Canonical candidate to read a spine. -/
def shadow (r : Hy (Spine ℝ)) : Spine K where
  p₀ := readExt r.p₀
  wide := readExt r.wide
  near := readExt r.near
  quiet := readExt r.quiet
  orient := readExt r.orient
  a := readExt r.a
  len := readExt r.len
  red := readExt r.red
  ut := readExt r.ut
  uz := readExt r.uz
  vz := readExt r.vz
  gCart := shadowExt r.gCart
  chart := shadowExt r.chart
  pitch := shadowExt r.pitch
  ℓ := shadowExt r.ℓ
  τ := shadowExt r.τ
  dz := shadowExt r.dz
  Φ := shadowExt r.Φ
  Ω := shadowExt r.Ω
  unchart := Function.curry (shadowExt (uncurry r.unchart))
  k := Function.curry (shadowExt (uncurry r.k))
  gauss := Function.curry (shadowExt (uncurry r.gauss))
  ungauss := Function.curry (shadowExt (uncurry r.ungauss))
  A := Function.curry (shadowExt (uncurry r.A))
  B := Function.curry (shadowExt (uncurry r.B))
  C := Function.curry (shadowExt (uncurry r.C))
  ρ := Function.curry (shadowExt (uncurry r.ρ))
  ξ := Function.curry (shadowExt (uncurry r.ξ))

theorem shadow_congr {r s : Hy (Spine ℝ)} (h : Ev (r = s)) :
    shadow r = shadow s := by
  simp only [shadow]
  congr 1
  all_goals
    first
    | apply readExt_congr
    | apply shadowExt_congr
    | apply congrArg Function.curry; apply shadowExt_congr
    exact h.mono (by intro i e; rw [e])

end Spine

namespace Ann

/-- Canonical candidate to read a marked annulus. -/
def shadow (r : Hy (Ann ℝ)) : Ann K where
  toSpine := Spine.shadow r.toSpine
  pdag := readExt r.pdag
  offR := readExt r.offR
  offL := readExt r.offL
  door := readExt r.door

theorem shadow_congr {r s : Hy (Ann ℝ)} (h : Ev (r = s)) :
    shadow r = shadow s := by
  simp only [shadow]
  congr 1
  · exact Spine.shadow_congr (h.mono (congrArg Ann.toSpine))
  all_goals
    apply readExt_congr
    exact h.mono (by intro i e; rw [e])

end Ann

/-! ## Reading placement data -/

namespace Grid

structure Link (g : Grid K) (r : Hy (Grid ℝ)) : Prop where
  p : Reads g.p r.p
  q : Reads g.q r.q

def shadow (r : Hy (Grid ℝ)) : Grid K where
  p := readExt r.p
  q := readExt r.q

theorem shadow_congr {r s : Hy (Grid ℝ)} (h : Ev (r = s)) :
    shadow r = shadow s := by
  simp only [shadow]
  congr 1
  · exact readExt_congr (h.mono (congrArg Grid.p))
  · exact readExt_congr (h.mono (congrArg Grid.q))

theorem Link.shadow_eq {g : Grid K} {r : Hy (Grid ℝ)} (h : g.Link r) :
    shadow r = g := by
  simp only [shadow, readExt_eq h.p, readExt_eq h.q]

end Grid

namespace Spot

structure Link (z : Spot K) (r : Hy (Spot ℝ)) : Prop where
  pJ : Reads z.pJ r.pJ
  j : z.j.Link r.j
  e : z.e.Link r.e

def shadow (r : Hy (Spot ℝ)) : Spot K where
  pJ := readExt r.pJ
  j := Grid.shadow r.j
  e := Grid.shadow r.e

theorem shadow_congr {r s : Hy (Spot ℝ)} (h : Ev (r = s)) :
    shadow r = shadow s := by
  simp only [shadow]
  congr 1
  · exact readExt_congr (h.mono (congrArg Spot.pJ))
  · exact Grid.shadow_congr (h.mono (congrArg Spot.j))
  · exact Grid.shadow_congr (h.mono (congrArg Spot.e))

theorem Link.shadow_eq {z : Spot K} {r : Hy (Spot ℝ)} (h : z.Link r) :
    shadow r = z := by
  simp only [shadow, readExt_eq h.pJ, h.j.shadow_eq, h.e.shadow_eq]

end Spot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
