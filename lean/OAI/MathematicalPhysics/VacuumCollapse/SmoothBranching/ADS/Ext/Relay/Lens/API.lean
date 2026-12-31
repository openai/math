module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Shot.Definitions

/-!
# Lens API

For a `Shot`, make a `Wing`, including warp, polarization, strip
registration and the global degree-one displacements used for
inversion (see `B.Stave.Core`). For example, we may have shot
geodesics for a displaced congruence just in a price neighborhood.
Local displacement germs are relevant on a portal; we can't just
use them around the whole strip-offset circle with no transition.
Periodicity and joint analyticity have to include the transition.

Here are the procedure's guarantees:

* legal wing, joint widths; real renderer;
* formulas at full ink, also for computations on the cylinder
  outside the reach of some of the aperture signals;
* expansions to resolve fine heading changes;
* covariant locality for comparing through shots;
* propagation of sharper arc tests (e.g., where the motion in
  some directions is larger than the geometry width).

The guarantees are packaged in `Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Stave Wing Ultra ZoomCalc
open scoped Matrix

/-! ## Mechanism -/

/-- Procedure for one snapshot. -/
structure Mechanism (A : Type) where
  fold : A → A → A
  warp : Shot A → Warp A
  leg : Shot A → Coord A → A
  skew : Shot A → A → Coord A → Coord A
  unskew : Shot A → A → Coord A → Coord A
  drift : Shot A → A → Coord A → A
  undrift : Shot A → A → Coord A → A
  w : Shot A → A → Coord A → Matrix (Fin 2) (Fin 2) A
  pol : Shot A → A → Coord A → Matrix (Fin 2) (Fin 2) A

namespace Mechanism

variable {A : Type} [Field A]

/-- Displacement to read at an offset. -/
def mu (m : Mechanism A) (f : Shot A) (z : A) : A :=
  f.tau * m.fold f.port z

/-- Wing output. -/
def wing (m : Mechanism A) (f : Shot A) : Wing A where
  chart := f.chart
  warp := m.warp f
  leg := m.leg f
  theta := f.theta
  shine := f.shine
  canvas := f.canvas
  hinge := f.hinge
  skew := m.skew f
  unskew := m.unskew f
  drift := m.drift f
  undrift := m.undrift f
  knit := f.knit
  fine := f.fine
  u z := f.u (m.mu f z)
  q := f.q
  p := f.p
  w := m.w f
  pol := m.pol f

end Mechanism

/-- A lens, for all shots. -/
structure Apparatus where
  real : Mechanism ℝ
  sim [Zoom] : Mechanism K

variable [Zoom]

/-! ## Polarization formulas -/

def rot (x : K) : M2 :=
  !![K.cos x, -K.sin x; K.sin x, K.cos x]

/-- Upper triangular orthonormal dyad. -/
def root (G : M2) : M2 :=
  let p := K.sqrt (G 0 0)
  let q := K.sqrt G.det
  !![p⁻¹, -(G 0 1) / (p * q); 0, p/q]

/-- Spin coefficient in that frame; second argument is the metric derivative. -/
def omega (G d : M2) : K :=
  (d 0 1 - d 0 0 / G 0 0 * G 0 1) / (2 * K.sqrt G.det)

namespace Shot
variable (f : Shot K)

def spin (μ : K) (a : Coord K) : K :=
  omega (f.screen μ a) (difZ (f.screen μ) a (0, 1))

def angle (μ : K) (a : Coord K) : K :=
  ∫ᶻ s in 0..a.2, f.spin μ (a.1, s)

/-! ## Expansions -/

/-- Position correction in core coordinates. -/
def correction (a : Coord K) : Coord K :=
  let b := difZ (fun μ => f.hit μ a) 0 1
  let v := (f.core a)⁻¹ *ᵥ b
  (fun i => v i.castSucc, v 3)

/-- Heading on a displaced ruling. -/
def head (μ : K) (a : Coord K) : K4 :=
  difZ (f.hit μ) a (0, 1)

/-- Change of heading per unit displacement, comparing at a common position. -/
def mismatch (a : Coord K) : K4 :=
  difZ (fun μ => f.head μ a) 0 1 - difZ (f.head 0) a (f.correction a)

end Shot

/-- Formulas on full ink. `w` is the wing; `μ` the displacement function.
In particular calibration doesn't cost wavelengths of the tile. -/
structure Formulas (r : Gear) (f : Shot K) (w : Wing K) (μ : K → K)
    (a : Coord K) : Prop where
  hit (z) : w.hit z a = f.hit (μ z) a
  jac {z} : z ∈ r.portal → w.jac z a = f.jac (μ z) a
  opt {z} : z ∈ r.portal → w.opt z a = f.opt (μ z) a

  primitive (z) : w.w z a =
    ∫ᶻ s in 0..a.2, (1 / 2 : K) • (f.screen (μ z) (a.1, s))⁻¹
  pol (z) : w.pol z a =
    root (f.screen (μ z) a) * rot (-f.angle (μ z) a)

  plus : w.warp.plus (w.warp.bend a) = f.plus a
  minus : w.warp.minus (w.warp.bend a) = f.minus a
  slope : w.warp.slope a = f.tilt a
  g : w.warp.g (w.warp.bend a) = pair (w.w 0 a) (f.q a.1)
  leg : w.leg (w.warp.bend a) =
    f.tilt a * w.warp.g (w.warp.bend a) - pair (w.w 0 a) (f.p a.1)
  stretch : difZ w.warp.aff (w.warp.bend a) (0, 1) = (f.rate a)⁻¹
  slope_deriv : difZ w.warp.slope a (0, 1) = f.rate a
  gain : difZ w.warp.g (w.warp.bend a) (0, 1) = f.gain a

/-- First-order expansions at a given offset and chart point. -/
structure Estimates (r : Gear) (f : Shot K) (w : Wing K) (μ : K → K)
    (a : Coord K) (z : K) : Prop where
  skew : Price (2*r.pitch - r.b) (w.skew z a - μ z • f.correction a)
  unskew : Price (2*r.pitch - r.b) (w.unskew z a + μ z • f.correction a)
  drift : Price (r.pitch - r.b) (w.drift z a - (μ z / f.tau) * (f.ratio a - 1))
  head : Price (2*r.pitch - r.b)
    (f.head (μ z) a - f.head 0 (w.enter z a) - μ z • f.mismatch a)
  head_leave : Price (2*r.pitch - r.b)
    (f.head (μ z) (w.leave z a) - f.head 0 a - μ z • f.mismatch a)

/-! ## Covariant locality -/

namespace Shot

/-- Matching of filled ray germs under an affine map. -/
def Mirrors (M : M4) (x : K4) (f g : Shot K) (a b : Coord K) : Prop :=
  ∀ᶠ d : K × Coord K in nhdsZ 0,
    let u := f.hit d.1 (a+d.2)
    let v := g.hit d.1 (b+d.2)
    v = M *ᵥ u + x ∧ Mᵀ * g.g v * M = f.g u

/-- Through-input criterion at marked endpoints. -/
structure Local (M : M4) (x : K4) (f g : Shot K) (a b : Coord K) : Prop where
  first : 9/10 ≤ f.ink a
  second : 9/10 ≤ g.ink b
  snd : a.2 = b.2
  tau : f.tau = g.tau
  port : f.port = g.port
  q : f.q a.1 = g.q b.1
  p : f.p a.1 = g.p b.1
  tile : ∀ᶠ d in nhdsZ 0,
    f.tile (a.1+d) - f.tile a.1 = g.tile (b.1+d) - g.tile b.1
  u : ∀ᶠ d : K × Launch K in nhdsZ 0,
    f.u d.1 (a.1+d.2) - f.u 0 a.1 = g.u d.1 (b.1+d.2) - g.u 0 b.1
  mirrors {s} : s ∈ Set.uIcc 0 a.2 → Mirrors M x f g (a.1, s) (b.1, s)

end Shot

/-- Some matching of outputs at marked endpoints. E.g., the aperture
signals don't occur in this criterion. -/
structure Alike (M : M4) (x : K4) (f g : Wing K) (a b : Coord K) : Prop where
  pos : g.chart.pos b = M *ᵥ f.chart.pos a + x
  hit (z) : g.hit z b = M *ᵥ f.hit z a + x
  u (z) : f.u z a.1 - f.u 0 a.1 = g.u z b.1 - g.u 0 b.1
  skew (z) : f.skew z a = g.skew z b
  unskew (z) : f.unskew z a = g.unskew z b
  drift (z) : f.drift z a = g.drift z b
  undrift (z) : f.undrift z a = g.undrift z b
  w (z) : f.w z a = g.w z b
  pol (z) : f.pol z a = g.pol z b
  slope : f.warp.slope a = g.warp.slope b
  coord : f.warp.g (f.warp.bend a) = g.warp.g (g.warp.bend b)
  leg : f.leg (f.warp.bend a) = g.leg (g.warp.bend b)

/-! ## Arc tests

Sharper paths can be tested by transporting cumulative quantities along
the entire ruling from launch. `Along` is one such criterion. No joint
liftability in the path parameter `t` is assumed, and no arc condition
on endpoint coordinates in absolute terms.
-/

/-- Relative variation higher than valuation zero (used for nonzero quantities). -/
def Steady (f : K → K) : Prop :=
  ∀ t ∈ delta, High 0 (f t / f 0 - 1)

/-- Rotation reaches positions through ink by quadrature. We allow testing the
integrands at nonuniform parameterizations of the ruling.

`σ` gives affine time, `ds` its derivative in the prefix parameter. -/
structure Route (a : K → Coord K) (σ ds : K → K → K) : Prop where
  start {t} : t ∈ delta → σ t 0 = 0
  finish {t} : t ∈ delta → σ t 1 = (a t).2
  into {t} : t ∈ delta → Set.MapsTo (σ t) (Set.Icc 0 1) (Set.uIcc 0 (a t).2)
  lifts {t} : t ∈ delta → LiftsOn (σ t) (Set.Icc 0 1)
  lifts_ds {t} : t ∈ delta → LiftsOn (ds t) (Set.Icc 0 1)
  deriv {t j} : t ∈ delta → j ∈ Set.Ioo 0 1 → HasDifZ (σ t) j 1 (ds t j)
  weight {j} : j ∈ Set.Icc 0 1 → Arc (fun t => ds t j)

namespace Shot

/-- Thickened arc and steadiness criterion at a prefix. -/
structure Follows (r : Gear) (f : K → Shot K) (a : K → Coord K) : Prop where
  hit {d μ} : High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t => (f t).hit μ (a t+d) - (f t).hit 0 (a t))
  g {d μ} : High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t => (f t).g ((f t).hit μ (a t+d)))
  det : Steady (fun t => ((f t).screen 0 (a t)).det)
  diagonal : Steady (fun t => (f t).screen 0 (a t) 0 0)

/-- Endpoint criterion at a path of full ink points.

To pay for trigonometric functions in quadratures we ask for price-zero
angle variation. Certain central denominator terms are to be steady; the
triangular screen root is not to move much in its own frame. `ratio`
pays for testing the drift with a bandwidth.

This criterion doesn't include all possible bandwidth requirements. For
example, for testing the slope at some bandwidth we can check the `tilt`
of the shot directly; we know the wing will return that value. -/
structure Along (r : Gear) (f : K → Shot K) (a : K → Coord K) : Prop where
  tau {t} : t ∈ delta → (f t).tau = (f 0).tau
  port {t} : t ∈ delta → (f t).port = (f 0).port
  ink {t} : t ∈ delta → 9/10 ≤ (f t).ink (a t)
  route : ∃ σ ds, Route a σ ds ∧ ∀ j ∈ Set.Icc 0 1,
    Follows r f (fun t => ((a t).1, σ t j))
  tile {d} : High (r.pitch/3) d →
    Arc (fun t => (f t).tile ((a t).1+d) - (f t).tile (a t).1)
  u {d μ} : High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t => (f t).u μ ((a t).1+d) - (f t).u 0 (a t).1)
  q : Arc (fun t => (f t).q (a t).1)
  p : Arc (fun t => (f t).p (a t).1)
  angle {t} : t ∈ delta → Price 0 ((f t).angle 0 (a t) - (f 0).angle 0 (a 0))
  root_change {t} : t ∈ delta →
    Price 0 ((root ((f 0).screen 0 (a 0)))⁻¹ * root ((f t).screen 0 (a t)))

  opt : Steady (fun t => (f t).opt 0 (a t) 0)
  core : Steady (fun t => ((f t).core (a t)).det)
  charge : Steady (fun t => (f t).charge (a t))
  rate : Steady (fun t => (f t).rate (a t))
  ratio_steady : Steady (fun t => (f t).ratio (a t))
  ratio {t} : t ∈ delta → High r.cap ((f t).ratio (a t) - (f 0).ratio (a 0))

end Shot

/-- Arc properties supplied by the lens. This is focused on wing-specific
factors, including quantities using only derivatives of unwrapped phases. -/
structure Probes (r : Gear) (f : K → Shot K) (w : K → Wing K)
    (a : K → Coord K) : Prop where
  core : Arc (fun t => (f t).core (a t))
  slope : Arc (fun t => (w t).warp.slope (a t))
  g : Arc (fun t => (w t).warp.g ((w t).warp.bend (a t)))
  leg : Arc (fun t => (w t).leg ((w t).warp.bend (a t)))
  gain : Arc (fun t => difZ (w t).warp.g ((w t).warp.bend (a t)) (0, 1))
  stretch : Arc (fun t => difZ (w t).warp.aff ((w t).warp.bend (a t)) (0, 1))
  theta (d) : Arc (fun t => difZ (w t).theta (a t).1 d)
  u (z d) : Arc (fun t => difZ (Function.uncurry (w t).u) (z, (a t).1) d)

  skew (z) : Arc (fun t => (w t).skew z (a t))
  unskew (z) : Arc (fun t => (w t).unskew z (a t))
  drift (z) : Arc (fun t => (w t).drift z (a t))
  drift_small (z) {t} : t ∈ delta → High r.cap ((w t).drift z (a t) - (w 0).drift z (a 0))

  primitive (z) : Arc (fun t => (w t).w z (a t))
  pol (z) : Arc (fun t => (w t).pol z (a t))
  pol_move (z) {t} : t ∈ delta →
    High 0 (((w 0).pol z (a 0))⁻¹ * (w t).pol z (a t) - 1)

  jac {z} : z ∈ r.portal → Arc (fun t => (w t).jac z (a t))
  cq {z} : z ∈ r.portal → Steady
    (fun t => pair ((w t).screen (f t).g 0 z (a t))⁻¹ ((w t).q (a t).1))
  jac_det {z} : z ∈ r.portal → Steady (fun t => ((w t).jac z (a t)).det)
  opt {z} : z ∈ r.portal → Arc (fun t => (w t).opt z (a t))
  first {z} : z ∈ r.portal → Steady (fun t => (w t).opt z (a t) 0)

/-! ## Strip-angle test

For a velocity field almost parallel to the central heading, the
mismatch resolves the angle to second order on displaced patches.
-/

def Shot.separation (f : Shot K) (a : Coord K) : K :=
  (f.mismatch a ⬝ᵥ (f.g (f.chart.pos a) *ᵥ f.mismatch a)) / 2

/-- Near-alignment at a central chart point, with proposed scale ratio. -/
def Shot.Aligns (r : Gear) (f : Shot K) (a : Coord K) (u : K4 → K4) (s : K) : Prop :=
  Price (3*r.pitch) (u (f.chart.pos a) - s • f.head 0 a)

structure Shot.Thin (r : Gear) (f : Shot K) (a : Coord K) (u : K4 → K4) : Prop where
  tiled : r.tiled = true
  light : Bright (f.chart.light a)
  price : Price (-100*r.b) (u (f.chart.pos a))
  low : Low (100*r.b) (u (f.chart.pos a))
  nearby {a'} : Price (r.pitch - r.b) (a'-a) →
    Price (r.pitch - 300*r.b) (u (f.chart.pos a') - u (f.chart.pos a))
  aligns {a'} : Price (r.pitch - r.b) (a'-a) → ∃ s, f.Aligns r a' u s
  separation : Low (100*r.b) (f.separation a)

structure Resolved (r : Gear) (f : Shot K) (w : Wing K) (a : Coord K) (u : K4 → K4) :
    Prop where
  center : High (400*r.b) (w.speed u f.g 0 a)
  band {z} : z ∈ r.band (1/10) (9/10) →
    ∃ p ∈ Set.Icc (2*r.pitch - 210*r.b) (2*r.pitch + 210*r.b),
      ExactPrice p (w.speed u f.g z a) ∧
      ∀ t ∈ disc r.offset z, High p (w.speed u f.g t a - w.speed u f.g z a)
  expansion {s} : f.Aligns r a u s → ∀ ⦃z k⦄, IntK k → z-k ∈ r.portal →
    Price (3*r.pitch - 1000*r.b) (w.speed u f.g z a -
      (f.tau * (z-k))^2 * s * f.separation a)

/-! ## Guarantees -/

structure Fold (P : K) (b : ℝ) (F : K → K) : Prop where
  port {z} : |z| ≤ P → F z = z
  period : PeriodicZ F
  small (z) : |F z| ≤ 100 * P
  regular : UniformZ b F

structure Guarantees (m : Mechanism K) (n : Mechanism ℝ) (h : ℝ) (r : Gear) : Prop where
  legal {f} : Shot.Solo h r f → (m.wing f).Legal r f.g
  render {f} {F : Hy (Shot ℝ)} : Shot.Solo h r f → f.Renders h F →
    (m.wing f).Renders (n.wing F)
  quality {ρ : Type} [Finite ρ] {f : (ρ → K) → Shot K} :
    Shot.Quality h r f → Wing.Quality r (fun v => m.wing (f v))
  fold {f} : Shot.Solo h r f → Fold f.port r.offset (m.fold f.port)
  formulas {f} : Shot.Solo h r f → ∀ ⦃a⦄, 9/10 ≤ f.ink a →
    Formulas r f (m.wing f) (m.mu f) a
  estimates {f} : Shot.Solo h r f → ∀ ⦃a⦄, 9/10 ≤ f.ink a →
    ∀ z, Estimates r f (m.wing f) (m.mu f) a z
  resolved {f} : Shot.Solo h r f → ∀ ⦃a u⦄, f.Thin r a u →
    Resolved r f (m.wing f) a u
  probes {f : K → Shot K} {a} : (∀ t ∈ delta, Shot.Solo h r (f t)) → Shot.Along r f a →
    Probes r f (fun t => m.wing (f t)) a
  alike {f g} {h' : ℝ} {r'} : Shot.Solo h r f → Shot.Solo h' r' g → ∀ ⦃M x a b⦄,
    Shot.Local M x f g a b → Alike M x (m.wing f) (m.wing g) a b
  affine {f g} {h' : ℝ} {r'} : Shot.Solo h r f → Shot.Solo h' r' g →
    g = { f with chart := g.chart, g := g.g, hit := g.hit } →
    ∀ ⦃M x⦄, (∀ a, f.Filled a → Shot.Mirrors M x f g a a) →
    m.wing g = { m.wing f with chart := g.chart }

private def trivialMechanism (A : Type) [Field A] : Mechanism A where
  fold _ := 0
  warp _ := ⟨0, 0, 0, 0, 0⟩
  leg _ := 0
  skew _ := 0
  unskew _ := 0
  drift _ := 0
  undrift _ := 0
  w _ := 0
  pol _ := 0

instance : Nonempty Apparatus :=
  ⟨⟨trivialMechanism _, trivialMechanism _⟩⟩

/-- Lens guarantees across all shots and zooms. -/
def Works (d : Apparatus) : Prop :=
  ∀ [Zoom] h r, Guarantees d.sim d.real h r

/-- Contract for the lens construction. -/
class Theory : Prop where
  create : ∃ d, Works d
  solo : ∀ [Zoom] {h : ℝ} {r : Gear}
    {ρ : Type} [Finite ρ] {f : (ρ → K) → Shot K},
    Shot.Quality h r f → ∀ v, Shot.Solo h r (f v)

@[no_expose] def apparatus : Apparatus :=
  Classical.epsilon Works

/-- Renderer over the reals. -/
def raw : Mechanism ℝ := apparatus.real

/-- Lens at the current zoom. -/
def lens : Mechanism K := apparatus.sim

theorem valid [Theory] (h : ℝ) (r : Gear) : Guarantees lens raw h r :=
  (show Works apparatus from Classical.epsilon_spec Theory.create) h r

theorem Shot.Quality.solo [Theory] {h : ℝ} {r : Gear}
    {ρ : Type} [Finite ρ] {f : (ρ → K) → Shot K}
    (hf : Shot.Quality h r f) (v : ρ → K) : Shot.Solo h r (f v) :=
  Theory.solo hf v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
