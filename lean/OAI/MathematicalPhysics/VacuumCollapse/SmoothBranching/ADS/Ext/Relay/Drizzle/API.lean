module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Precise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel.RangeFoot
public import Mathlib.LinearAlgebra.Determinant

/-!
# Moving congruence charts

Sharp width tools for relay pencils (ADS rgeo and attachment).
A `Profile` describes the infinitesimal motions we want. Spatial
widths are measured in Cartesian coordinates except radius at
a different scale; we may also allow extra turns and translations.
We work locally about one **pose**, i.e., spectator, launch label,
and *affine* time. No extra price loss for pulling output motions
to input motions.

* `Trust`: geometric criterion on an ordinary congruence chart. Gives
  a holomorphic isomorphism at this resolution. Compatible with
  cutting down, to get `Heel.Ticket` on thinner regions.
* `Flies`: go back to the geodesic launch data. In particular gives
  pose holomorphy from size/motion estimates even though the sharp
  analytic widths might be highly anisotropic.
* Through these motions, test for the `Along` condition of the lens;
  this uses calibration estimates.

Results in the contract `Theory`.

## Map

Part of the zoom-calculus replacement for differentiating the
trajectory families, shooting construction and heading laws, e.g.
ADS `rgeo`, rates (higher jets discussion under "Freezing the
transverse bases") and `rattach`, "Dependence of the ruling integrals
on the nominal metric". The *criteria* here concern analytic
widths. For example we ask the user to check the swing estimate on
families of true trajectories, not on arbitrary-order jets. Our
motions need not be exactly the ones there (e.g. our `Profile`
uses the same threshold for scaled radius displacement, affordable
ordinary shifts and change of affine time; we keep affine time
instead of changing the clock to latitude). Take a threshold that
works simultaneously for the purposes at hand. Optionally allow
larger translations and azimuthal turns; this is especially convenient
when exploiting the symmetries directly or working with probes in
equivariant frames.

`Theory` lists main results. Proofs (`Proof`) go as follows:

* Position chart: `Drift` = holomorphy on `box` + forward size
  assumptions. `Trust` adds just the lower bound for the scaled
  Jacobian at the center and, for the wind profile, separation
  from axis there. `Trust.bij`, `pull` then give the isomorphism.
  Idea: Match target translation/rotation shifts and correct at
  ordinary price, solving a disc problem in four normalized
  coordinates. Chart output by replacing one Cartesian coordinate
  with a scale-adapted quadratic (the `mark`); then the Jacobian
  condition is exactly the unit determinant condition here.
  Only correct launch labels and affine time, holding spectator
  fixed. We get existence and uniqueness by contraction.
  Uniqueness works even if different shifts were chosen (the
  turn is determined up to ordinary motions when off axis).
* `Raises`: tightening a profile doesn't require re-verifying
  estimates on motions from scratch! Can interpolate between
  poses by an arc in the original box, with shifts, attaining both
  with enough room to gain mileage by holomorphy.
  Also, can re-center throughout the box.
* ODE: `Rain` includes metric width, fuel for ODE estimates, and
  `swing`, the phase control. `Flies` also includes launch conditions;
  implies holomorphy of path output via `Geod.Corridor`, using a
  shifted trajectory as corridor center. Obtain `Drift` if also
  given the radial control. Separate application to
  `Lens.Shot.Along`: on paths in the box, if the additional
  pricing, fringe holomorphy etc. (`Trim`) are also available.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Drizzle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set ZoomCalc Room Room.Zones DSL Stave
open Heel Geod

section

variable [Zoom]

/-! ## Basic shapes -/

/-- Choose the pace or wind shape; see `Heel.Grid`. -/
inductive Profile where
  | pace (F : Frame)
  | wind (F : Frame) (b : Breeze)

/-- Linear normalizer, actual labels to normalized labels. For
`wind`, axes 0, 1 are the ones used for time translation and rotation
(respectively). We use the affine coordinate as is. -/
abbrev Ruler := Launch K ≃ₗ[K] Launch K

def shift (θ φ : K) (x : K4) : K4 := AxK.shiftT θ (AxK.rot φ x)

def post (Z : Step → K4) (e : Step) : Pin := (e.1, Z e)

namespace Profile

def σ : Profile → K
  | pace F | wind F _ => F.σ

def grid : Profile → Heel.Grid
  | pace F => .pace F
  | wind F b => .wind F b

def T (p : Profile) : ℝ := p.grid.T

def J : Profile → ℝ
  | pace F => F.T
  | wind _ b => b.J

def μ : Profile → K
  | pace _ => 1
  | wind _ b => b.μ

def windy : Profile → Prop
  | pace _ => False
  | wind _ _ => True

variable (p : Profile)

structure Valid : Prop where
  j : 0 ≤ p.J
  price : Price 0 p.σ
  ne : p.σ ≠ 0
  mu : Price 0 p.μ

/-- The same extra mileage goes onto all the axes; on the softer ones
we may also put more. -/
structure Raises (P p : Profile) : Prop where
  scale : P.σ = p.σ
  le : p.T ≤ P.T
  gain : P.T - p.T ≤ P.J - p.J
  wind : P.windy → p.windy ∧ P.μ = p.μ

/-- Standard skid, i.e., how tightly to follow launch data. -/
def skid (n : Ruler) : Skid := fun x y =>
  let l := n (y.2 - x.2)
  High p.J (y.1 - x.1) ∧ High p.J (p.μ * l 0) ∧ High p.J (l 1) ∧ High p.T (l 2)

/-- Ordinary motion between poses. -/
def run (n : Ruler) (e e' : Step) : Prop := reaches p.grid (p.skid n) e e'

def box (n : Ruler) (e : Step) : Set Step := {e' | p.run n e e'}

/-- Allowed time and angle shifts. -/
def whiff (θ φ : K) : Prop :=
  match p with
  | pace _ => θ = 0 ∧ φ = 0
  | wind _ b => High b.J (b.μ * θ) ∧ High b.J φ

/-- Motion with specified shifts. -/
structure Surge (p : Profile) (n : Ruler) (e e' : Step) (θ φ : K) : Prop where
  dv : High p.J (e'.1 - e.1)
  whiff : p.whiff θ φ
  lab : High p.T (n (e'.2.1 - e.2.1) - ![θ, φ, 0])
  time : High p.T (e'.2.2 - e.2.2)

/-- Corresponding motion on output. -/
structure Gust (p : Profile) (x y : Pin) (θ φ : K) : Prop where
  dv : High p.J (y.1 - x.1)
  whiff : p.whiff θ φ
  loc : High p.T (y.2 - shift θ φ x.2)
  stride : High p.T (stride p.σ x y)

/-! ## Position chart -/

/-- Radial estimate. -/
structure Rim (p : Profile) (n : Ruler) (Z : Step → K4) (e : Step) : Prop where
  rad : ExactPrice 0 (radius (Z e))
  stride {e'} : p.run n e e' → High p.T ((radius (Z e') - radius (Z e)) / p.σ)

structure Drift (p : Profile) (n : Ruler) (Z : Step → K4) (e : Step) : Prop
    extends Rim p n Z e where
  valid : p.Valid
  hol : Hol Z (p.box n e)
  fast {e' θ φ} : p.Surge n e e' θ φ → High p.T (Z e' - shift θ φ (Z e))

/-- Jacobian as in `Guide.jac`. -/
def jac (Z : Step → K4) (e : Step) : Mat4 K :=
  let D := difZ (fun a => Z (e.1, a)) e.2
  basis4 (fun i => D (Pi.single i 1, 0)) (D (0, 1))

/-- Normalized volume ratio. -/
def cortex (n : Ruler) (Z : Step → K4) (e : Step) : K :=
  (jac Z e).det / (p.σ * n.toLinearMap.det)

/-- Criterion for both directions. -/
structure Trust (p : Profile) (n : Ruler) (Z : Step → K4) (e : Step) : Prop
    extends Drift p n Z e where
  det : Low 0 (p.cortex n Z e)
  off : p.windy → Low 0 (AxK.cylrad (Z e))

/-- Matching up on a thinner region, for getting `Ticket`.
On the left a cut of the grid neighborhood,
on the right the cloud for a possibly finer skid. -/
structure Cut (p : Profile) (n : Ruler) (Z : Step → K4) (e : Step)
    (c : Charts) (s : Skid) (q : Set Pin) : Prop where
  near : ∀ x ∈ q, p.grid.near (post Z e) x
  iff_mem {e'} : p.run n e e' → (post Z e' ∈ q ↔ e' ∈ cloud p.grid s e)
  sub : cloud p.grid s e ⊆ p.box n e
  self : e ∈ cloud p.grid s e
  pair : ∀ b ∈ cloud p.grid s e, ∀ d ∈ cloud p.grid s e, reaches p.grid s b d
  pos : ∀ b ∈ cloud p.grid s e, (c b.1).pos b.2 = Z b

end Profile

/-! ## Flow and metric -/

/-- We will use scales both equal to one. -/
def units : Geod.Scale := ⟨1, 1⟩

/-- Like `Safe` (unit scales), omitting analytic widths. Available from
`Round.Fuel` with an appropriate radius and momentum multiplier. -/
structure Fresh (h : ℝ) (g : Background K) (z : Phase K) (s : K) : Prop where
  reach : Reaches g z s
  tank : ∃ (B : ℝ) (r : K) (L : K → K),
    Tank units (K.real B) r L g (track g z s) s ∧
    PrefixBudget (K.real B) L ∧ Low h r

/-- Size test on a momentum multiplier to keep the ordinary tank
budget finite. -/
def fits (lam : K) : Prop :=
  ∃ C : ℝ, 0 < C ∧ (K.real C)⁻¹ ≤ |lam| ∧ |lam| ≤ K.real C

/-- Consistent denominator price. -/
def fixed (U : Set Step) (f : Step → K) : Prop :=
  ∃ h, ∀ e ∈ U, ExactPrice h (f e)

/-- Track endpoint in a family (prefix `t`, from 0 to 1). -/
def pass (g : K → Background K) (z : Step → Phase K) (s : Step → K)
    (t : K) (e : Step) : Phase K :=
  track (g e.1) (z e) (s e) t

def blow (θ φ : K) (z : Phase K) : Phase K := (shift θ φ z.1, AxK.rot φ z.2)

namespace Profile

/-- Metric widths on shifted probes; no stride restriction. (`Arc`s
of shifts are given.) -/
def Mist (p : Profile) (g : K → Background K) (x : Pin) : Prop :=
  ∀ ⦃v θ φ y⦄, Arc v → Arc θ → Arc φ → Arc y →
    (∀ t ∈ delta, High p.J (v t - x.1) ∧ p.whiff (θ t) (φ t) ∧
      High p.T (y t - shift (θ t) (φ t) x.2)) →
    Arc (fun t => g (v t) (y t))

/-- Criterion along flights. We will add launch holomorphy. -/
structure Rain (p : Profile) (n : Ruler) (g : K → Background K)
    (z : Step → Phase K) (s : Step → K) (e : Step) : Prop where
  valid : p.Valid
  fresh {b} : p.run n e b → Fresh p.T (g b.1) (z b) (s b)
  mist (t) : t ∈ Icc 0 1 → p.Mist g (e.1, (pass g z s t e).1)
  swing {b θ φ} : p.Surge n e b θ φ → ∀ t ∈ Icc 0 1,
    High p.T (pass g z s t b - blow θ φ (pass g z s t e))

/-- Holomorphy through some prefix. -/
structure Clear (p : Profile) (n : Ruler) (g : K → Background K)
    (z : Step → Phase K) (s : Step → K) (e : Step) (t : K) : Prop where
  phase : Hol (pass g z s t) (p.box n e)
  metric : Hol (fun b => g b.1 (pass g z s t b).1) (p.box n e)
  vel : Hol (fun b => Geod.vel (g b.1) (pass g z s t b)) (p.box n e)

end Profile

/-! ## With launches -/

def duration (b : Step) : K := b.2.2
def ambient (d : K → Guide K) : K → Background K := fun v => (d v).g

def socket (d : K → Guide K) (b : Step) : Socket K := (d b.1).target b.2

def start (d : K → Guide K) (b : Step) : Phase K :=
  (d b.1).start b.2.1 ((d b.1).j b.2.1)

def pose (d : K → Guide K) (b : Step) : K4 := (d b.1).Z b.2

namespace Profile

/-- Criterion on guide flights through this box. -/
structure Flies (p : Profile) (n : Ruler) (d : K → Guide K) (e : Step) : Prop
    extends Rain p n (ambient d) (start d) duration e where
  q : Hol (fun b => (d b.1).q b.2.1) (p.box n e)
  lead : Hol (fun b => (d b.1).lead b.2.1) (p.box n e)
  j : Hol (fun b => (d b.1).j b.2.1) (p.box n e)
  pos_b : ∀ b ∈ p.box n e, 0 < (socket d b).b
  pos_delta : ∀ b ∈ p.box n e, 0 < (socket d b).delta
  det : fixed (p.box n e) (fun b => (socket d b).E.det)
  b : fixed (p.box n e) (fun u => (socket d u).b)
  delta : fixed (p.box n e) (fun u => (socket d u).delta)

/-- Enough fee to allow label offsets at price above `h`. -/
structure Enough (p : Profile) (n : Ruler) (h : ℝ) : Prop where
  le : p.T ≤ h
  lab {l} : High h l → High p.T (n l)

end Profile

/-! ## Along and lens criteria -/

def apron (h : ℝ) (U : Set Step) : Set Step :=
  {x | ∃ e ∈ U, ∃ l, High h l ∧ x = (e.1, e.2.1 + l, e.2.2)}

/-- Fringe holomorphy. For lens motion only needed on an `apron`. -/
structure Silk (f : K → Fringe K) (U : Set Step) : Prop where
  tile : Hol (fun x => (f x.1).tile x.2.1) U
  base : Hol (fun x => (f x.1).base x.2.1) U
  tilt : Hol (fun x => (f x.1).tilt x.2.1) U
  focus : Hol (fun x => (f x.1).focus x.2.1) U
  bias : Hol (fun x => (f x.1).bias x.2.1) U

def ok (h : ℝ) (d : K → Guide K) (e : Step) : Prop :=
  ∃ h' ≤ h, ∃ w, (d e.1).Ready h' w e.2

def ok' (h : ℝ) (d : K → Guide K) (f : K → Fringe K) (e : Step) : Prop :=
  ∃ h' ≤ h, (f e.1).Ready h' (d e.1) e.2.1

/-- Additional price controls through a region for the lens test.
Here we target sharp motions with good screen conditioning (`Stable`
at expense zero) and `cap` zero; for others see `Lens.Shot.Precise`. -/
structure Spry (o : K → Lens.Shot K) (U : Set Step) : Prop where
  screen : ∀ e ∈ U, ∀ s ∈ uIcc 0 e.2.2, Price 0 ((o e.1).screen 0 (e.2.1, s))
  inv : ∀ e ∈ U, ∀ s ∈ uIcc 0 e.2.2, Price 0 (((o e.1).screen 0 (e.2.1, s))⁻¹)
  ds : ∀ e ∈ U, ∀ s ∈ uIcc 0 e.2.2,
    Price 0 (difZ ((o e.1).screen 0) (e.2.1, s) (0, 1))
  q : Hol (fun x => (o x.1).q x.2.1) U
  p : Hol (fun x => (o x.1).p x.2.1) U
  opt : fixed U (fun e => (o e.1).opt 0 e.2 0)
  core : fixed U (fun e => ((o e.1).core e.2).det)
  charge : fixed U (fun e => (o e.1).charge e.2)
  rate : fixed U (fun e => (o e.1).rate e.2)
  ratio : ∀ e ∈ U, ExactPrice 0 ((o e.1).ratio e.2)

/-- Additional inputs for the lens motion test, on a possibly
thinner region `U`. No inclusion relation with the box needed; we'll
just test on paths lying in both. -/
structure Trim (h : ℝ) (d : K → Guide K) (f : K → Fringe K)
    (r : Gear) (o : K → Lens.Shot K) (U : Set Step) : Prop where
  pay : fee h ≤ r.pitch / 3
  cap : r.cap = 0
  guide : ∀ e ∈ U, ok h d e
  fringe : ∀ e ∈ U, ok' h d f e
  silk : Silk f (apron h U)
  spry : Spry o U
  overlay (v) : Overlay (o v) (d v) (f v)
  tau (v v') : (o v).tau = (o v').tau
  port (v v') : (o v).port = (o v').port

end

/-! ## Contract -/

open Profile

class Theory : Prop where
  /- Output shapes -/
  gust_near :
    ∀ [Zoom] {p : Profile} {x y θ φ}, p.Gust x y θ φ →
      p.Valid → ExactPrice 0 (radius x.2) → p.grid.near x y
  arc_gust :
    ∀ [Zoom] {p : Profile} {x : Pin}, p.Valid → ExactPrice 0 (radius x.2) →
      (p.windy → Low 0 (AxK.cylrad x.2)) →
      ∀ {a}, Arc a → (∀ t ∈ delta, p.grid.near x (a t)) →
      ∃ θ φ, Arc θ ∧ Arc φ ∧ ∀ t ∈ delta, p.Gust x (a t) (θ t) (φ t)
  /- Position chart -/
  center_drift :
    ∀ [Zoom] {p : Profile} {n Z e}, p.Drift n Z e →
      ∀ {b}, p.run n e b → p.Drift n Z b
  raise_drift :
    ∀ [Zoom] {p P : Profile} {n Z e}, p.Drift n Z e →
      P.Raises p → P.Drift n Z e
  near :
    ∀ [Zoom] {p : Profile} {n Z e}, p.Drift n Z e →
      ∀ {b}, p.run n e b → p.grid.near (post Z e) (post Z b)
  price :
    ∀ [Zoom] {p : Profile} {n Z e}, p.Drift n Z e →
      Price 0 (p.cortex n Z e)
  center :
    ∀ [Zoom] {p : Profile} {n Z e}, p.Trust n Z e →
      ∀ {b}, p.run n e b → p.Trust n Z b
  raise :
    ∀ [Zoom] {p P : Profile} {n Z e}, p.Trust n Z e →
      P.Raises p → P.Trust n Z e
  bij :
    ∀ [Zoom] {p : Profile} {n Z e}, p.Trust n Z e →
      BijOn (post Z) (p.box n e) {x | p.grid.near (post Z e) x}
  surge_iff :
    ∀ [Zoom] {p : Profile} {n Z e}, p.Trust n Z e →
      ∀ {b}, p.run n e b → ∀ θ φ,
        (p.Surge n e b θ φ ↔ p.Gust (post Z e) (post Z b) θ φ)
  pull :
    ∀ [Zoom] {p : Profile} {n Z e}, p.Trust n Z e →
      ∀ {a}, Arc a → (∀ t ∈ delta, p.grid.near (post Z e) (a t)) →
        ∃ b, Arc b ∧ ∀ t ∈ delta, p.run n e (b t) ∧ post Z (b t) = a t
  ticket :
    ∀ [Zoom] {p : Profile} {n Z e}, p.Trust n Z e →
      ∀ {c s q}, p.Cut n Z e c s q → Heel.Ticket p.grid s c e q

  /- Normalizing tanks -/
  of_fuel :
    ∀ [Zoom] {g z t} {C : ℝ} {r lam h}, Round.Fuel g z t (K.real C) r →
      fits lam → Low h r → Fresh h g (Round.rescale lam z) (t / lam)
  of_safe :
    ∀ [Zoom] {h v g z s}, Safe h ⟨1, v⟩ g z s → fits v → Fresh h g z s
  safe :
    ∀ [Zoom] {h g z s}, Fresh h g z s → 0 ≤ h →
      (∀ t ∈ Icc 0 1, Hol g (disc h (track g z s t).1)) →
      Safe h units g z s

  /- Flow -/
  of_pull :
    ∀ [Zoom] {p : Profile} {g : K → Background K} {x : Pin}, p.Valid →
      Hol (fun a : K × K × K × K4 => g a.1 (shift a.2.1 a.2.2.1 a.2.2.2))
        {a | High p.J (a.1 - x.1) ∧ p.whiff a.2.1 a.2.2.1 ∧ a.2.2.2 ∈ disc p.T x.2} →
      p.Mist g x
  of_hol :
    ∀ [Zoom] {F : Frame} {g : K → Background K} {x : Pin},
      Hol (Function.uncurry g) (disc F.T x) → (pace F).Mist g x
  center_rain :
    ∀ [Zoom] {p : Profile} {n g z s e}, p.Rain n g z s e →
      ∀ {b}, p.run n e b → p.Rain n g z s b
  safe_box :
    ∀ [Zoom] {p : Profile} {n g z s e}, p.Rain n g z s e →
      ∀ {b}, p.run n e b → Safe p.T units (g b.1) (z b) (s b)
  clears :
    ∀ [Zoom] {p : Profile} {n g z s e}, p.Rain n g z s e →
      Hol z (p.box n e) → Hol s (p.box n e) →
      ∀ t ∈ Icc 0 1, p.Clear n g z s e t
  raise_rain :
    ∀ [Zoom] {p P : Profile} {n g z s e}, p.Rain n g z s e →
      Hol z (p.box n e) → Hol s (p.box n e) →
      P.Raises p → P.Rain n g z s e
  center_flies :
    ∀ [Zoom] {p : Profile} {n d e}, p.Flies n d e →
      ∀ {b}, p.run n e b → p.Flies n d b
  raise_flies :
    ∀ [Zoom] {p P : Profile} {n d e}, p.Flies n d e →
      P.Raises p → P.Flies n d e
  hol_start :
    ∀ [Zoom] {p : Profile} {n d e}, p.Flies n d e →
      Hol (start d) (p.box n e)
  sky :
    ∀ [Zoom] {p : Profile} {n d e}, p.Flies n d e →
      ∀ t ∈ Icc 0 1, p.Clear n (ambient d) (start d) duration e t
  hol_pose :
    ∀ [Zoom] {p : Profile} {n d e}, p.Flies n d e →
      Hol (pose d) (p.box n e)
  drift :
    ∀ [Zoom] {p : Profile} {n d e}, p.Flies n d e →
      p.Rim n (pose d) e → p.Drift n (pose d) e

  /- Along and lens -/
  guide :
    ∀ [Zoom] {p : Profile} {n d e h}, p.Flies n d e → p.Enough n h →
      ∀ {b}, Arc b → MapsTo b delta (p.box n e) →
      (∀ t ∈ delta, ok h d (b t)) →
      Guide.Along h (fun _ => units) (fun t => d (b t).1) (fun t => (b t).2)
  fringe :
    ∀ [Zoom] {h f d U}, Silk f (apron h U) →
      ∀ {b}, Arc b → MapsTo b delta U →
      (∀ t ∈ delta, ok' h d f (b t)) →
      Fringe.Along h (fun t => f (b t).1) (fun t => d (b t).1) (fun t => (b t).2)
  along :
    ∀ [Zoom] {p : Profile} {n d e h}, p.Flies n d e → p.Enough n h →
      ∀ {f r o U}, Trim h d f r o U →
      ∀ {b}, Arc b → MapsTo b delta (p.box n e) → MapsTo b delta U →
      (∀ t ∈ delta, 9/10 ≤ (o (b t).1).ink (b t).2) →
      ∀ {w}, (∀ v, Lens.Shot.Solo w r (o v)) →
        Lens.Shot.Along r (fun t => o (b t).1) (fun t => (b t).2)

namespace Profile.Gust
export Drizzle.Theory (gust_near arc_gust)
end Profile.Gust

namespace Profile.Drift
export Drizzle.Theory (center_drift raise_drift near price)
end Profile.Drift

namespace Profile.Trust
export Drizzle.Theory (center raise bij surge_iff pull ticket)
end Profile.Trust

namespace Fresh
export Drizzle.Theory (of_fuel of_safe safe)
end Fresh

namespace Profile.Mist
export Drizzle.Theory (of_pull of_hol)
end Profile.Mist

namespace Profile.Rain
export Drizzle.Theory (center_rain safe_box clears raise_rain)
end Profile.Rain

namespace Profile.Flies
export Drizzle.Theory (center_flies raise_flies hol_start sky hol_pose drift guide along)
end Profile.Flies

namespace Silk
export Drizzle.Theory (fringe)
end Silk

/-! ## Elementary operations -/

variable [Zoom]

namespace Profile
variable {p P : Profile}

theorem J_le_T (p : Profile) : p.J ≤ p.T := by
  cases p with
  | pace _ => exact le_rfl
  | wind _ _ => exact le_max_right ..

theorem Valid.t (h : p.Valid) : 0 ≤ p.T := h.j.trans p.J_le_T

theorem Raises.refl (p : Profile) : p.Raises p :=
  ⟨rfl, le_rfl, by simp, fun h => ⟨h, rfl⟩⟩

theorem Raises.J_le (h : P.Raises p) : p.J ≤ P.J := by linarith only [h.le, h.gain]

theorem Raises.valid (h : P.Raises p) (hp : p.Valid) : P.Valid := by
  refine ⟨hp.j.trans h.J_le, h.scale.symm ▸ hp.price, h.scale.symm ▸ hp.ne, ?_⟩
  cases P with
  | pace _ => exact Price.one
  | wind _ _ => rw [(h.wind trivial).2]; exact hp.mu

theorem whiff_zero (p : Profile) : p.whiff 0 0 := by
  cases p <;> simp [whiff]

variable {θ φ θ' φ' : K}

theorem whiff.time (h : p.whiff θ φ) : High p.J (p.μ * θ) := by
  cases p with
  | pace _ => simp [h.1]
  | wind _ _ => exact h.1

theorem whiff.turn (h : p.whiff θ φ) : High p.J φ := by
  cases p with
  | pace _ => simp [h.2]
  | wind _ _ => exact h.2

theorem whiff.neg (h : p.whiff θ φ) : p.whiff (-θ) (-φ) := by
  cases p with
  | pace _ => simp [whiff, h.1, h.2]
  | wind _ _ => exact ⟨by rw [mul_neg]; exact h.1.neg, h.2.neg⟩

theorem whiff.add (h : p.whiff θ φ) (k : p.whiff θ' φ') : p.whiff (θ + θ') (φ + φ') := by
  cases p with
  | pace _ => simp [whiff, h.1, h.2, k.1, k.2]
  | wind _ _ => exact ⟨by rw [mul_add]; exact h.1.add k.1, h.2.add k.2⟩

theorem whiff.down (h : P.whiff θ φ) (k : P.Raises p) : p.whiff θ φ := by
  cases P with
  | pace _ => rw [h.1, h.2]; exact whiff_zero p
  | wind _ _ =>
    have ht := h.time.mono k.J_le
    rw [(k.wind trivial).2] at ht
    cases p with
    | pace _ => exact False.elim (k.wind trivial).1
    | wind _ _ => exact ⟨ht, h.turn.mono k.J_le⟩

variable {n : Ruler}

theorem skid_iff {x y} :
    p.skid n x y ↔
      High p.J (y.1 - x.1) ∧
      High p.J (p.μ * n y.2 0 - p.μ * n x.2 0) ∧
      High p.J (n y.2 1 - n x.2 1) ∧ High p.T (n y.2 2 - n x.2 2) := by
  simp only [skid, map_sub, Pi.sub_apply, mul_sub]

theorem skid.refl (p : Profile) (n : Ruler) (x) : p.skid n x x := by
  simp [skid_iff]

theorem skid.symm {x y} (h : p.skid n x y) : p.skid n y x := by
  rw [skid_iff] at *
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨a.sub_symm, b.sub_symm, c.sub_symm, d.sub_symm⟩

theorem skid.trans {x y z} (h : p.skid n x y) (k : p.skid n y z) : p.skid n x z := by
  rw [skid_iff] at *
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨a', b', c', d'⟩ := k
  exact ⟨a'.sub_trans a, b'.sub_trans b, c'.sub_trans c, d'.sub_trans d⟩

variable {e b c : Step}

theorem mem_box : b ∈ p.box n e ↔ p.run n e b := .rfl

theorem run.refl (p : Profile) (n : Ruler) (e : Step) : p.run n e e :=
  ⟨.refl .., by simp⟩

theorem here : e ∈ p.box n e := run.refl p n e

theorem run.symm (h : p.run n e b) : p.run n b e :=
  ⟨h.1.symm, h.2.sub_symm⟩

theorem run.trans (h : p.run n e b) (k : p.run n b c) : p.run n e c :=
  ⟨h.1.trans k.1, k.2.sub_trans h.2⟩

theorem run.box_eq (h : p.run n e b) : p.box n b = p.box n e :=
  Set.ext fun _ => ⟨h.trans, h.symm.trans⟩

theorem surge_zero_iff :
    p.Surge n e b 0 0 ↔
      High p.J (b.1 - e.1) ∧ High p.T (n (b.2.1 - e.2.1)) ∧ High p.T (b.2.2 - e.2.2) := by
  have z : ![(0:K), 0, 0] = 0 := by ext i; fin_cases i <;> rfl
  constructor
  · intro h
    exact ⟨h.dv, by simpa only [z, sub_zero] using h.lab, h.time⟩
  · rintro ⟨h, k, l⟩
    exact ⟨h, whiff_zero _, by rwa [z, sub_zero], l⟩

theorem Surge.refl (p : Profile) (n : Ruler) (e : Step) : p.Surge n e e 0 0 := by
  simp [surge_zero_iff]

theorem Surge.symm (h : p.Surge n e b θ φ) : p.Surge n b e (-θ) (-φ) := by
  refine ⟨h.dv.sub_symm, h.whiff.neg, ?_, h.time.sub_symm⟩
  have z : ![-θ, -φ, 0] = -![θ, φ, 0] := by ext i; fin_cases i <;> simp
  rw [← neg_sub b.2.1, map_neg, z, neg_sub_neg]
  exact h.lab.sub_symm

theorem Surge.trans (h : p.Surge n e b θ φ) (k : p.Surge n b c θ' φ') :
    p.Surge n e c (θ+θ') (φ+φ') := by
  refine ⟨k.dv.sub_trans h.dv, h.whiff.add k.whiff, ?_, k.time.sub_trans h.time⟩
  have z : ![θ+θ', φ+φ', 0] = ![θ, φ, 0] + ![θ', φ', 0] := by ext i; fin_cases i <;> simp
  have u : c.2.1 - e.2.1 = (b.2.1 - e.2.1) + (c.2.1 - b.2.1) :=
    (by rw [add_comm, sub_add_sub_cancel])
  rw [u, map_add, z, ← sub_add_sub_comm]
  exact h.lab.add k.lab

theorem Surge.down (h : P.Surge n e b θ φ) (k : P.Raises p) : p.Surge n e b θ φ :=
  ⟨h.dv.mono k.J_le, h.whiff.down k, h.lab.mono k.le, h.time.mono k.le⟩

theorem Surge.run (h : p.Surge n e b θ φ) (hp : p.Valid) : p.run n e b := by
  let l := n (b.2.1 - e.2.1)
  have h0 : High p.J (l 0 - θ) := (h.lab.apply 0).mono p.J_le_T
  have h1 : High p.J (l 1 - φ) := (h.lab.apply 1).mono p.J_le_T
  have h2 : High p.T (l 2 - 0) := h.lab.apply 2
  rw [sub_zero] at h2
  have hm := hp.mu.mul_high h0
  rw [zero_add, mul_sub] at hm
  have hh := hm.add h.whiff.time
  have hh' := h1.add h.whiff.turn
  rw [sub_add_cancel] at hh hh'
  exact ⟨⟨h.dv, hh, hh', h2⟩, h.time⟩

theorem run_pace {F : Frame} :
    (pace F).run n e b ↔
      High F.T (b.1 - e.1) ∧ High F.T (n (b.2.1 - e.2.1)) ∧ High F.T (b.2.2 - e.2.2) := by
  rw [high_pi_iff]
  constructor
  · rintro ⟨⟨hv, h₀, h₁, h₂⟩, hs⟩
    rw [μ, one_mul] at h₀
    refine ⟨hv, fun i => ?_, hs⟩
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro ⟨hv, hl, hs⟩
    exact ⟨⟨hv, by rw [μ, one_mul]; exact hl 0, hl 1, hl 2⟩, hs⟩

theorem run.surge_pace {F : Frame} (h : (pace F).run n e b) : (pace F).Surge n e b 0 0 :=
  surge_zero_iff.mpr (run_pace.mp h)

theorem run.surge_wind {F : Frame} {w : Breeze} (h : (wind F w).run n e b) :
    (wind F w).Surge n e b (n (b.2.1 - e.2.1) 0) (n (b.2.1 - e.2.1) 1) := by
  obtain ⟨⟨hv, h₀, h₁, h₂⟩, hs⟩ := h
  refine ⟨hv, ⟨h₀, h₁⟩, ?_, hs⟩
  rw [high_pi_iff]
  intro i
  fin_cases i
  · simp
  · simp
  · change High _ (_ - (0:K))
    rw [sub_zero]
    exact h₂

theorem run.surge (h : p.run n e b) : ∃ θ φ, p.Surge n e b θ φ := by
  cases p with
  | pace _ => exact ⟨_, _, h.surge_pace⟩
  | wind _ _ => exact ⟨_, _, h.surge_wind⟩

theorem run.down (h : P.run n e b) (k : P.Raises p) (hp : p.Valid) : p.run n e b :=
  have ⟨_, _, g⟩ := h.surge
  (g.down k).run hp

theorem Raises.subset_box (h : P.Raises p) (hp : p.Valid) : P.box n e ⊆ p.box n e :=
  fun _ hb => run.down hb h hp

theorem Enough.apron {h} (w : p.Enough n h) (hp : p.Valid) :
    apron h (p.box n e) ⊆ p.box n e := by
  rintro _ ⟨b, hb, l, hl, rfl⟩
  apply (mem_box.mp hb).trans
  refine (surge_zero_iff.mpr ?_).run hp
  simpa using w.lab hl

theorem Drift.gust {Z} (h : p.Drift n Z e) (k : p.Surge n e b θ φ) :
    p.Gust (post Z e) (post Z b) θ φ :=
  ⟨k.dv, k.whiff, h.fast k, h.stride (k.run h.valid)⟩

theorem pose_jac (d : K → Guide K) (e : Step) :
    jac (pose d) e = (d e.1).jac e.2 := rfl

/-- If not cutting any thinner in a `Ticket` application. -/
theorem Trust.full_ticket [Drizzle.Theory] {Z} (h : p.Trust n Z e) {c : Charts}
    (hc : ∀ b ∈ p.box n e, (c b.1).pos b.2 = Z b) :
    Ticket p.grid (p.skid n) c e {x | p.grid.near (post Z e) x} := by
  exact h.ticket {
    near := fun _ hx => hx
    iff_mem hb := ⟨fun _ => hb, fun _ => h.toDrift.near hb⟩
    sub := fun _ hb => hb
    self := run.refl p n e
    pair := fun _ hb _ hc => (run.symm hb).trans hc
    pos := hc }

end Profile

theorem Fresh.bumpUnit [Drizzle.Theory] {h g z s v}
    (k : Safe h ⟨1, v⟩ g z s) (hv : fits v) : Safe h units g z s :=
  (Fresh.of_safe k hv).safe k.nonneg k.hol

theorem Fresh.mono {h h' g z s} (k : Fresh h g z s) (le : h ≤ h') :
    Fresh h' g z s := by
  obtain ⟨B, r, L, h₁, h₂, h₃⟩ := k.tank
  exact ⟨k.reach, B, r, L, h₁, h₂, h₃.mono le⟩

theorem fixed.mono {U V f} (h : fixed U f) (sub : V ⊆ U) : fixed V f :=
  h.imp (fun _ k e he => k e (sub he))

theorem Silk.mono {f U V} (h : Silk f U) (sub : V ⊆ U) : Silk f V :=
  ⟨h.tile.mono sub, h.base.mono sub, h.tilt.mono sub, h.focus.mono sub, h.bias.mono sub⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Drizzle
