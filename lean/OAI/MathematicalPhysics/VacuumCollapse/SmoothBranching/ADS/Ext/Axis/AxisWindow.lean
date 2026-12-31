module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core

/-!
# WKB window estimates

The oscillator technique of ADS bchirp (e.g., "Equations at successive frequency
scales" and discussion of the inversion for a secular label); F A2. We work in one
**window**. Think: a patch in spacetime, viewed through a boost, with one label
carrying a fast phase.

Operations specified here:

* Symbol inversion / TT propagation, on a linearized problem. A step used for
  fixed-point iteration, against the actual linearization `L`, is cheaper than a
  whole inverse.
* Testing for recovery -- vital for peeling off layers after the iteration. Here
  it takes advantage of the TT step having an exact derivative property.
* Price estimates to get contraction in a slightly refined weight (the refinement
  accounts for the complementary block being solved at higher order than the TT block).
  Hence one can repeat the step arbitrarily many times.

A key hypothesis is a **stripped rate**, i.e., amplitude width after stripping
the phase. This will be guaranteed by qualitative closure properties (there is no
reference here to prices or counts of terms in a representation of the amplitude).

API contract: `Booster`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Raw SW
open scoped Matrix

section
variable [Zoom]

abbrev Scalar := K4 → KC
abbrev Vector := K4 → SW.Vec KC
abbrev Lane := K4 → SW.Lane KC
abbrev Screen := K4 → Fin 2 → KM

/-! ## One-dimensional inverse -/

/-- A ruling curve and endpoint/switch data. The root of the calculation
is at `now`. We use an integral operator sending $f$ to a primitive.

* For a switch from 0 to 1 within an interval of interest, choose endpoints
  either side of switch. Then only motion towards the switch is sampled
  from outside. More precisely one samples along the path from the point of
  estimation to and through the switch.
* To use a fixed initial point choose `left = right` there, and switch zero.
-/
structure Rail where
  now : K
  curve : K → K4
  left : K
  right : K
  switch : K → K
  domain : Set K

namespace Rail

variable (r : Rail)

/-- Primitive. -/
def take (f : K → SW.Lane KC) (t : K) : SW.Lane KC :=
  (∫ᶻ a in r.left..t, r.switch a • f a) +
  ∫ᶻ a in r.right..t, (1 - r.switch a) • f a

def slope (a : K) : K := difZ r.switch a 1

/-- Initial datum operator, so $take(f') = f - average(f)$. -/
def average (f : K → SW.Lane KC) : SW.Lane KC :=
  r.switch r.left • f r.left + (1 - r.switch r.right) • f r.right +
  ∫ᶻ a in r.left..r.right, r.slope a • f a

/-- Assumptions at one evaluation. Even if evaluating nearby to `now`,
we can use this same rail. The data need not come from any global foliation.
Curve differentiation isn't needed here; for contraction we will require a
driver condition about differentiation along the curve. -/
structure Good (fee : ℝ) (D : Set K4) (z : K4) : Prop where
  here : r.curve r.now = z
  left : Set.uIcc r.left r.now ⊆ r.domain
  right : Set.uIcc r.right r.now ⊆ r.domain
  near : NearZ r.now r.domain
  maps : Set.MapsTo r.curve r.domain D
  curve : LiftsOn r.curve r.domain
  switch : LiftsOn r.switch r.domain
  slope : LiftsOn r.slope r.domain
  hasDifZ : ∀ t ∈ r.domain, HasDifZ r.switch t 1 (r.slope t)
  price_left : Price (-fee) (r.now - r.left)
  price_right : Price (-fee) (r.now - r.right)
  price_switch : PriceOn r.domain (-fee) r.switch

/-- Points sampled by the primitive. -/
def samples : Set K :=
  {t ∈ Set.uIcc r.left r.now | r.switch t ≠ 0} ∪
  {t ∈ Set.uIcc r.right r.now | r.switch t ≠ 1}

theorem Good.samples_subset {r : Rail} {fee D z} (h : r.Good fee D z) :
    r.samples ⊆ r.domain :=
  Set.union_subset (fun _ hx => h.left hx.1) (fun _ hx => h.right hx.1)

end Rail

/-! ## Window -/

/-- Data to calibrate inversion at one label.

* `S` is in boosted coordinates $z$, mapped by `chart` into the user's spacetime $x$.
  We also change scale: multiply metrics by a constant.
* `e` is the representative phase factor, with $de/e = in k$.
* We use a nearby **model** metric and momentum. We store its inverse and a
  model volume factor (we won't need any exact volume property here).
* In the secular case the model momentum is null, we have a TT frame, and
  we have a scalar amplitude factor for that frame. The ray direction
  is normalized by multiplying by $b$.
* For each evaluation point of TT propagation: either use a rail or use an
  algebraic inverse (factor `socket`). The latter is useful for example if
  there is another phase giving a decisive frequency along a ray.
* One can also insert small scalar adjustments in the inversion formulas;
  `fine` for principal part and `fineTT` for transport. (Use 1 for no adjustment.)
-/
structure Window where
  secular : Bool
  fee : ℝ
  rate : ℝ
  speed : ℝ
  S : Set K4
  chart : K4 → K4
  scale : KC
  e : Scalar
  n : KC
  k : Vector
  m : MF
  u : MF
  p : Vector
  v : Vector
  vol : Scalar
  h : Screen
  amp : Scalar
  b : Scalar
  rail : K4 → Option Rail
  socket : Scalar
  taper : Scalar
  fine : Scalar
  fineTT : Scalar

namespace Window

variable (w : Window)

def jac (z : K4) : KM := Matrix.of fun i j => (EE.Spot.dv w.chart z j i : K)

/-- Metric in boosted coordinates and scale. -/
def metric (g : MF) (z : K4) : KM :=
  w.scale • ((w.jac z)ᵀ * g (w.chart z) * w.jac z)

def volume (g : MF) (z : K4) : KC :=
  w.scale ^ 2 * (w.jac z).det * Raw.vol g (w.chart z)

/-- Stripped, boosted amplitudes. -/
def Y (y : MF) (z : K4) : KM :=
  (w.e z)⁻¹ • w.metric y z

def F (f : MF) (z : K4) : KM :=
  ((w.e z)⁻¹ * (w.jac z).det) •
    ((w.jac z)⁻¹ * f (w.chart z) * ((w.jac z)⁻¹)ᵀ)

def q (z : K4) : KC := SW.sq (w.u z) (w.p z)

/-! ## The inversion formulas

We write $y,f$ for the inputs (field and density). -/

def slice (y : MF) (z : K4) : KM := cut (w.p z) (w.v z) (w.Y y z)

def tested (f : MF) (z : K4) : KM := test (w.p z) (w.v z) (w.F f z)

/-- Principal response. For secular, this recovers the complementary block. -/
def principal (f : MF) (z : K4) : KM :=
  (w.fine z * (w.n ^ 2 * w.vol z)⁻¹) •
    (if w.secular then complement (w.m z) (w.p z) (w.v z) (w.F f z)
      else virtual (w.m z) (w.p z) (w.v z) (w.q z)⁻¹ (w.F f z))

def render (z : K4) (t : SW.Lane KC) : KM :=
  w.amp z • writeTT (w.h z) t

def label (y : MF) (z : K4) : SW.Lane KC :=
  (w.amp z)⁻¹ • readTT (w.u z) (w.h z) (w.Y y z)

/-- Off the TT block. Also defined for unsliced fields. -/
def rest (y : MF) (z : K4) : KM :=
  if w.secular then w.Y y z - w.render z (w.label y z)
  else w.Y y z

/-- Read off transport RHS. -/
def make (f : MF) (z : K4) : SW.Lane KC :=
  fun j => w.fineTT z * (KC.I / 4) * (w.amp z)⁻¹ * w.b z *
    (w.n * w.vol z)⁻¹ * EE.pair (w.h z j) (w.F f z)

def algebraic (y f : MF) (z : K4) : KM :=
  w.slice y z - w.principal f z

/-- Point formula (before taper). For virtual use only `algebraic`. -/
def plugged (y f : MF) (z : K4) : KM :=
  w.algebraic y f z - w.render z (w.socket z • w.make f z)

/-- Ruling integral formula (before taper). -/
def along (y f : MF) (r : Rail) (t : K) : KM :=
  w.algebraic y f (r.curve t) - w.render (r.curve t)
    (r.average (fun b => w.label y (r.curve b)) + r.take (fun b => w.make f (r.curve b)) t)

/-- Agreement of the response $a = Cy - Tf$ with the inversion formulas.

In the rail case the agreement includes a germ along the rail; recovery can
take advantage of it by differentiation.
-/
structure Answers (y f a : MF) : Prop where
  virtual : w.secular = false → ∀ z ∈ w.S, w.Y a z = w.taper z • w.algebraic y f z
  plugged : w.secular = true → ∀ z ∈ w.S, w.rail z = none →
    w.Y a z = w.taper z • w.plugged y f z
  along : w.secular = true → ∀ z ∈ w.S, ∀ r, w.rail z = some r →
    NearZ r.now {t | w.Y a (r.curve t) = w.taper (r.curve t) • w.along y f r t}

def conn (z : K4) : Matrix (Fin 2) (Fin 2) KC :=
  SW.conn (w.u z) (EE.Spot.dm w.m z) (w.p z) (EE.Spot.dv w.p z) (w.h z)
    (fun i j => EE.Spot.dm (fun z' => w.h z' j) z i) (w.amp z)
    (fun i => Cal.D i w.amp z) (w.amp z)⁻¹ (w.b z)

/-- Model transport equation on TT labels. -/
def drive (y : MF) (z : K4) : SW.Lane KC :=
  w.b z • (∑ i, ((w.u z *ᵥ w.p z) i) • EE.Spot.dv (w.label y) z i) +
    w.conn z *ᵥ w.label y z

/-! ## Assumptions for window estimates -/

/-- Tolerance parameter. -/
def slack : ℝ := 10^9 * w.fee

/-- Extra price for the complementary block in secular inversion. -/
def premium : ℝ := w.rate + 10^7 * w.fee

/-- Accuracy required of the model at order zero. -/
def target : ℝ :=
  if w.secular then w.speed + w.slack else w.slack

def Wide (D : Set K4) : Prop :=
  ∀ z ∈ D, disc w.rate z ⊆ D

def Thick {B : Type} [Arcs B] (g : K4 → B) : Prop :=
  ∀ z ∈ w.S, Hol g (disc w.rate z)

structure Fluid {B R : Type} [Arcs B] [Reps B R] (g : K4 → B) : Prop where
  thick : w.Thick g
  lifts : LiftsOn g w.S

abbrev Light {B : Type} [Prices B] (g : K4 → B) : Prop :=
  PriceOn w.S (-w.fee) g

/-- Payload condition for amplitudes. `y` here includes the carrier wave. -/
def Soft (y : Scalar) : Prop :=
  w.Thick fun z => (w.e z)⁻¹ * y (w.chart z)

def SoftM (y : MF) : Prop :=
  ∀ i j, w.Soft (fun x => y x i j)

/-- Sliced at every point. -/
def Sliced (y : MF) : Prop :=
  ∀ z ∈ w.S, Slice (w.v z) (w.Y y z)

/-- Geometry for inversion. Eikonal accuracy is encoded by comparison of
actual phase momentum and metric with models. In the secular case accuracy
at order zero beats the reciprocal of the frequency.
-/
structure Good : Prop where
  fee : 0 < w.fee
  rate : 0 ≤ w.rate
  speed : (if w.secular then 2 * w.rate else w.rate) + w.slack ≤ w.speed
  wide : w.Wide w.S
  chart : w.Fluid w.chart
  jac_good : ∀ z ∈ w.S, (w.jac z).det ≠ 0
  jac : w.Fluid w.jac
  jac_inv : w.Fluid fun z => (w.jac z)⁻¹
  scale : w.scale ≠ 0
  -- Phase
  n : w.n ≠ 0
  price_n : Price (-w.speed) w.n
  price_inv_n : Price w.speed w.n⁻¹
  e : ∀ z ∈ w.S, w.e z ≠ 0
  lifts_inv_e : LiftsOn (fun z => (w.e z)⁻¹) w.S
  hol_e : ∀ z ∈ w.S, ∃ t, Hol w.e (disc t z)
  d_e : ∀ z ∈ w.S, ∀ i, Cal.D i w.e z = KC.I * w.n * w.k z i * w.e z
  k : w.Thick w.k
  close_k : PriceOn w.S w.target (w.k - w.p)
  -- Model
  setup : ∀ z ∈ w.S, Setup (w.m z) (w.u z) (w.p z) (w.v z)
  m : w.Thick w.m
  u : w.Thick w.u
  p : w.Thick w.p
  light_m : w.Light w.m
  light_u : w.Light w.u
  light_p : w.Light w.p
  light_v : w.Light w.v
  vol : ∀ z ∈ w.S, w.vol z ≠ 0
  light_vol : w.Light w.vol
  light_inv_vol : w.Light fun z => (w.vol z)⁻¹
  fine : PriceOn w.S (10^8 * w.fee) (fun z => w.fine z - 1)
  light_taper : w.Light w.taper
  -- Virtual
  virtual : w.secular = false → ∀ z ∈ w.S, w.q z ≠ 0
  light_inv_q : w.secular = false → w.Light fun z => (w.q z)⁻¹
  -- Secular
  null : w.secular = true → ∀ z ∈ w.S, w.q z = 0
  frame : w.secular = true → ∀ z ∈ w.S, Frame (w.u z) (w.p z) (w.v z) (w.h z)
  h : w.secular = true → w.Fluid w.h
  amp : w.secular = true → w.Thick w.amp
  inv_amp : w.secular = true → w.Fluid fun z => (w.amp z)⁻¹
  amp_ne : w.secular = true → ∀ z ∈ w.S, w.amp z ≠ 0
  b_ne : w.secular = true → ∀ z ∈ w.S, w.b z ≠ 0
  lifts_u : w.secular = true → LiftsOn w.u w.S
  lifts_inv_vol : w.secular = true → LiftsOn (fun z => (w.vol z)⁻¹) w.S
  lifts_b : w.secular = true → LiftsOn w.b w.S
  light_amp : w.secular = true → w.Light w.amp
  light_inv_amp : w.secular = true → w.Light fun z => (w.amp z)⁻¹
  light_b : w.secular = true → w.Light w.b
  light_h : w.secular = true → w.Light w.h
  fineTT : w.secular = true →
    PriceOn w.S (w.rate + 10^8 * w.fee) (fun z => w.fineTT z - 1)
  lifts_fineTT : w.secular = true → LiftsOn w.fineTT w.S
  socket : w.secular = true → ∀ z ∈ w.S, w.rail z = none →
    w.socket z ≠ 0 ∧ Price (-w.fee) (w.socket z)
  rail : w.secular = true → ∀ z ∈ w.S, ∀ r, w.rail z = some r → r.Good w.fee w.S z

/-- Coarser prices for conversion to/from boosts. -/
structure Bounds (c : ℝ) : Prop where
  speed : w.speed ≤ c
  scale : Price (-c) w.scale
  scale_inv : Price (-c) w.scale⁻¹
  e : PriceOn w.S (-c) w.e
  e_inv : PriceOn w.S (-c) (fun z => (w.e z)⁻¹)
  jac : PriceOn w.S (-c) w.jac
  jac_inv : PriceOn w.S (-c) (fun z => (w.jac z)⁻¹)

/-- Metric tests in boosted coordinates. Only pointwise jets here. -/
structure Fits (Λ : KC) (g : MF) : Prop where
  value : PriceOn w.S w.target (w.metric g - w.m)
  volume : PriceOn w.S w.target (w.volume g - w.vol)
  first : PriceOn w.S (-w.rate - w.fee) (EE.Spot.dm (w.metric g))
  second : PriceOn w.S (-2 * w.rate - w.fee) (EE.Spot.ddm (w.metric g))
  lambda : Price (-2 * w.rate - w.fee) (Λ / w.scale)
  dg : w.secular = true →
    PriceOn w.S w.slack (EE.Spot.dm (w.metric g) - EE.Spot.dm w.m)

/-- Weight for the field, within a possibly smaller domain. -/
structure Weight (D : Set K4) (p : ℝ) (y : MF) : Prop where
  main : PriceOn D p (w.Y y)
  rest : w.secular = true → PriceOn D (p + w.premium) (w.rest y)

/-- The driver condition: handling the actual choice of ruling curve (or
the frequency used for a local algebraic inverse).

In the secular case, on this input field, model transport is well
approximated along the curve by actual differentiation. In the local case,
the socket multiplier already inverts model transport up to a small error.

Intended for fields of weight `p`: constraints on the fields can be used to
verify these tests (e.g., widths in transverse variables).
-/
structure Tracks (D : Set K4) (p : ℝ) (y : MF) : Prop where
  socket : w.secular = true → ∀ z ∈ D, w.rail z = none →
    Price (p + 10000 * w.fee) (w.socket z • w.drive y z - w.label y z)
  along : w.secular = true → ∀ z ∈ D, ∀ r, w.rail z = some r →
    ∃ d : K → SW.Lane KC, LiftsOn d r.domain ∧
      (∀ t ∈ r.domain, HasDifZ (fun a => w.label y (r.curve a)) t 1 (d t)) ∧
      PriceOn r.samples (p + 10000 * w.fee) (fun t => d t - w.drive y (r.curve t))

/-- The integration rails starting in `D` see only `D`. Use this for
localized contraction estimates. It isn't needed for recovery.
-/
def Closed (D : Set K4) : Prop :=
  w.secular = true → ∀ z ∈ D, ∀ r, w.rail z = some r → Set.MapsTo r.curve r.samples D

/-- Seed specifies only TT data for rail propagation, with known derivative;
we require this only at a point and absence of taper in a germ. -/
structure Chroma (z : K4) (seed : MF) (d : SW.Lane KC) : Prop where
  taper : w.taper z = 1
  rest : w.rest seed z = 0
  socket : w.secular = true → w.rail z = none → w.label seed z = 0
  along : w.secular = true → ∀ r, w.rail z = some r →
    NearZ r.now {t | w.taper (r.curve t) = 1} ∧
      HasDifZ (fun t => w.label seed (r.curve t)) r.now 1 d

/-- Recovery conditions at a point, homogeneous data. -/
abbrev Clear (z : K4) (seed : MF) := w.Chroma z seed 0

/-- Allowing small inhomogeneous data in recovery. -/
def Pale (z : K4) (seed : MF) (p : ℝ) : Prop :=
  ∃ d, w.Chroma z seed d ∧ Price (p + 4 * w.speed) ((w.b z)⁻¹ • d)

theorem Chroma.pale {w : Window} {z seed} (h : w.Clear z seed) (p : ℝ) : w.Pale z seed p :=
  ⟨_, h, by rw [smul_zero]; exact Price.zero⟩

theorem Pale.mono {w : Window} {z seed p p'} (h : w.Pale z seed p) (hp : p' ≤ p) :
    w.Pale z seed p' := by
  obtain ⟨d, hd, hsmall⟩ := h
  exact ⟨d, hd, hsmall.mono (by gcongr)⟩

end Window

/-- Common prerequisites on the background metric.

These don't fix any prices, and they allow us to work with calibration
tests involving only jets at individual points. -/
structure Regular (g : MF) : Prop where
  regular : ∃ r, UniformZ r g
  symm : ∀ z, (g z).IsSymm
  det : ∀ z, (g z).det ≠ 0

end

/-! ## API -/

class Booster : Prop where
  -- The point of the calibration: inverting the actual linearization
  -- recovers both blocks (the TT block as a transport derivative).
  calibrate : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {Λ g}, Regular g → w.Fits Λ g →
    ∀ {D}, D ⊆ w.S → w.Wide D →
    ∀ {r p y}, UniformZ r y → (∀ x, (y x).IsSymm) →
      w.SoftM y → w.Sliced y → w.Weight D p y →
    PriceOn D (p + (if w.secular then w.premium else 0) + 10^5 * w.fee)
      (w.principal (L Λ g y) - w.rest y) ∧
    (w.secular = true → PriceOn D (p + 10^5 * w.fee) (w.make (L Λ g y) - w.drive y))

  sliced : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {y f a}, w.Answers y f a → w.Sliced a
  contract : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {Λ g}, Regular g → w.Fits Λ g →
    ∀ {D}, D ⊆ w.S → w.Wide D → w.Closed D →
    ∀ {y a}, w.Answers y (L Λ g y) a → Lifts (L Λ g y) →
    ∀ {r}, UniformZ r y → (∀ x, (y x).IsSymm) → w.SoftM y → w.Sliced y →
    ∀ {p}, w.Weight D p y → w.Tracks D p y →
    w.Weight D (p + w.fee) a
  bound : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {D}, D ⊆ w.S → w.Closed D →
    ∀ {f a}, w.Answers 0 f a → Lifts f →
    ∀ {p}, PriceOn D p (w.F f) →
    w.Weight D p a

  -- At a fixed point, tested equations hold exactly where required.
  tested_zero : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {y f a seed}, w.Answers y f a → w.Sliced y → Lifts f → y = seed + a →
    ∀ {z}, z ∈ w.S → w.Clear z seed →
    w.tested f z = 0
  tested_small : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {y f a seed}, w.Answers y f a → w.Sliced y → Lifts f → y = seed + a →
    ∀ {z}, z ∈ w.S → ∀ {p}, w.Pale z seed p → Price p (w.tested f z)

  -- Facts also useful with drive present.
  principal_eq : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {y f a seed}, w.Answers y f a → w.Sliced y → y = seed + a →
    ∀ {z}, z ∈ w.S → w.taper z = 1 → w.principal f z = w.rest seed z
  derivative : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {y f a seed}, w.Answers y f a → w.Sliced y → Lifts f → y = seed + a →
    ∀ {z}, z ∈ w.S → w.secular = true → ∀ {r}, w.rail z = some r →
    NearZ r.now {t | w.taper (r.curve t) = 1} →
    HasDifZ (fun t => w.label seed (r.curve t)) r.now 1 (w.make f z)

  -- Cost to switch units. Localized to D; the application then recovers
  -- by covering the relevant points by windows.
  recover : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {Λ g}, Regular g → w.Fits Λ g →
    ∀ {c}, w.Bounds c →
    ∀ {D}, D ⊆ w.S → w.Wide D →
    ∀ {f r}, UniformZ r f → (∀ x, (f x).IsSymm) → w.SoftM f →
    (∃ p, PriceOn D p (fun z => f (w.chart z))) →
    ∀ {p}, PriceOn D p (w.tested f) → PriceOn D p (fun z => Raw.div g f (w.chart z)) →
    PriceOn D (p - 100 * c) (fun z => f (w.chart z))

  weight_in : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {c}, w.Bounds c → ∀ {D}, D ⊆ w.S →
    ∀ {p} {y : MF}, PriceOn D (p + 100 * c) (fun z => y (w.chart z)) →
    w.Weight D p y
  weight_out : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {c}, w.Bounds c → ∀ {D}, D ⊆ w.S →
    ∀ {p y}, w.Weight D p y →
    PriceOn D (p - 100 * c) (fun z => y (w.chart z))
  price_F : ∀ [Zoom] {w : Window}, w.Good →
    ∀ {c}, w.Bounds c → ∀ {D}, D ⊆ w.S →
    ∀ {p} {f : MF}, PriceOn D (p + 100 * c) (fun z => f (w.chart z)) →
    PriceOn D p (w.F f)

/-! ## Weight and algebra helpers -/

namespace Window

variable [Zoom] (w : Window)

theorem lin_metric : IsLinearMap KC w.metric where
  map_add x y := by
    funext z
    simp only [metric, Pi.add_apply, mul_add, add_mul, smul_add]
  map_smul c x := by
    funext z
    rw [Pi.smul_apply, metric, metric, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_comm]

theorem lin_Y : IsLinearMap KC w.Y where
  map_add x y := by
    funext z
    simp only [Y, w.lin_metric.map_add, Pi.add_apply, smul_add]
  map_smul c x := by
    funext z
    rw [Pi.smul_apply, Y, Y, w.lin_metric.map_smul, Pi.smul_apply, smul_comm]

theorem lin_F : IsLinearMap KC w.F where
  map_add x y := by
    funext z
    simp only [F, Pi.add_apply, mul_add, add_mul, smul_add]
  map_smul c x := by
    funext z
    rw [Pi.smul_apply, F, F, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_comm]

theorem lin_slice : IsLinearMap KC w.slice where
  map_add x y := by
    funext z
    simp only [slice, w.lin_Y.map_add, Pi.add_apply, (lin_cut _ _).map_add]
  map_smul c x := by
    funext z
    simp only [slice, w.lin_Y.map_smul, Pi.smul_apply, (lin_cut _ _).map_smul]

theorem lin_tested : IsLinearMap KC w.tested where
  map_add x y := by
    funext z
    simp only [tested, w.lin_F.map_add, Pi.add_apply, (lin_test _ _).map_add]
  map_smul c x := by
    funext z
    simp only [tested, w.lin_F.map_smul, Pi.smul_apply, (lin_test _ _).map_smul]

theorem lin_principal : IsLinearMap KC w.principal where
  map_add x y := by
    funext z
    simp only [principal, w.lin_F.map_add, Pi.add_apply]
    split
    · rw [(lin_complement _ _ _).map_add, smul_add]
    · rw [(lin_virtual _ _ _ _).map_add, smul_add]
  map_smul c x := by
    funext z
    simp only [principal, w.lin_F.map_smul, Pi.smul_apply]
    split
    · rw [(lin_complement _ _ _).map_smul, smul_comm]
    · rw [(lin_virtual _ _ _ _).map_smul, smul_comm]

theorem lin_render (z : K4) : IsLinearMap KC (w.render z) where
  map_add x y := by simp only [render, (lin_writeTT _).map_add, smul_add]
  map_smul c x := by rw [render, render, (lin_writeTT _).map_smul, smul_comm]

theorem lin_label : IsLinearMap KC w.label where
  map_add x y := by
    funext z
    simp only [label, w.lin_Y.map_add, Pi.add_apply, (lin_readTT _ _).map_add, smul_add]
  map_smul c x := by
    funext z
    simp only [label, w.lin_Y.map_smul, Pi.smul_apply, (lin_readTT _ _).map_smul]
    rw [smul_comm]

theorem lin_rest : IsLinearMap KC w.rest where
  map_add x y := by
    funext z
    simp only [rest, w.lin_Y.map_add, w.lin_label.map_add, Pi.add_apply]
    split
    · rw [(w.lin_render _).map_add, add_sub_add_comm]
    · rfl
  map_smul c x := by
    funext z
    simp only [rest, w.lin_Y.map_smul, w.lin_label.map_smul, Pi.smul_apply]
    split
    · rw [(w.lin_render _).map_smul, smul_sub]
    · rfl

theorem lin_make : IsLinearMap KC w.make where
  map_add x y := by
    funext z j
    simp only [make, w.lin_F.map_add, Pi.add_apply, (lin_pair _).map_add, mul_add]
  map_smul c x := by
    funext z j
    simp only [make, w.lin_F.map_smul, Pi.smul_apply, (lin_pair _).map_smul, mul_smul_comm]

variable {w} {D D' : Set K4} {p q : ℝ} {a b : MF}

theorem Weight.zero : w.Weight D p 0 := by
  constructor
  · rw [w.lin_Y.map_zero]
    exact .zero
  · intro _
    rw [w.lin_rest.map_zero]
    exact .zero

theorem Weight.add (ha : w.Weight D p a) (hb : w.Weight D p b) :
    w.Weight D p (a + b) where
  main := w.lin_Y.map_add a b ▸ ha.main.add hb.main
  rest hs := w.lin_rest.map_add a b ▸ (ha.rest hs).add (hb.rest hs)

theorem Weight.neg (ha : w.Weight D p a) : w.Weight D p (-a) where
  main := w.lin_Y.map_neg a ▸ ha.main.neg
  rest hs := w.lin_rest.map_neg a ▸ (ha.rest hs).neg

theorem Weight.sub (ha : w.Weight D p a) (hb : w.Weight D p b) :
    w.Weight D p (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem Weight.mono (ha : w.Weight D p a) (h : q ≤ p) : w.Weight D q a :=
  ⟨ha.main.mono h, fun hs => (ha.rest hs).mono (by gcongr)⟩

theorem Weight.subset (ha : w.Weight D p a) (h : D' ⊆ D) : w.Weight D' p a :=
  ⟨ha.main.subset h, fun hs => (ha.rest hs).subset h⟩

theorem Sliced.zero : w.Sliced 0 := by
  intro z _
  rw [w.lin_Y.map_zero]
  exact slice_zero _

theorem Sliced.sub (ha : w.Sliced a) (hb : w.Sliced b) : w.Sliced (a - b) := by
  intro z hz
  rw [w.lin_Y.map_sub]
  exact (ha z hz).sub (hb z hz)

theorem Good.closed (hw : w.Good) : w.Closed w.S :=
  fun hs _ hz _ hr _ ht =>
    let hg := hw.rail hs _ hz _ hr
    hg.maps (hg.samples_subset ht)

theorem Good.speed_ge (hw : w.Good) : w.rate + w.slack ≤ w.speed := by
  refine le_trans ?_ hw.speed
  gcongr
  split
  · linarith only [hw.rate]
  · exact le_rfl

theorem Good.speed_pos (hw : w.Good) : 0 < w.speed := by
  have h := hw.speed_ge
  rw [slack] at h
  linarith only [h, hw.fee, hw.rate]

end Window

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis
