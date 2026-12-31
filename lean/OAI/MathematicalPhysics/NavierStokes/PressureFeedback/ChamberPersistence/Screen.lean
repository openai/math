module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Manifest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Berth
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.FamilyDefs
public import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
public import OAI.Analysis.Fourier.RectangularTorus.Integral


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPersistence

open ChamberPackets Set _root_.MeasureTheory Chamber
open ChamberPackets.VX (Schedule Movie Loadout)
open ChamberPackets.RN (Wind)
open scoped ContDiff FastVector

/-! ## The nominal chamber -/

variable {p : ChamberPackets.CostBounds} (s : Schedule) (c : Camera p) (f : Staff)

/-- Voucher rate for use in persistence (`p.small`, not the much larger `p.big`). -/
abbrev W (p : CostBounds) := p.small 969

export ChamberPackets.VX (GevreyBound Split zone workspace)

def nominal : Wind := induced s.L s.H s.w

/-- Exact velocity of Y₀ (used on the workspace). -/
def transport : Wind := fun t => f.Yt₀ t ∘ Function.invFun (f.Y₀ t)

/-- Credentials of the reference. See also:
* `RN.Model`: `w` periodized exact two-form carry,
  `castle` and `castle_jet` prices,
  workspace contained in ball of radius L/1000, bounds on H.
* `woven.panel` there: exact nominal motion runs through closed endpoints
  (`Moves` guarantees diffeomorphism).
-/
structure Reference : Prop extends RN.Model s c f where
  div : ∀ t ∈ s.I, coordDivergence (s.H t) = 0
  approximate : ∀ t ∈ s.I, JetBoundOn 1 1 1 (nominal s t - transport f t)
    (workspace c f t) (p.big 4999)⁻¹

/-! ## Incoming loads

Hypotheses on a base, first or second-order load (cf. `def:RN`).
Spatially smooth; bounded, measurable histories; pointwise rather than AE
costs and output comparisons (so use representatives satisfying the hypotheses).
-/

/-- Periodic wind with measurable histories and bounds at every spatial order. -/
def Climate (h : Wind) : Prop := ∀ k, MeasPer k s.L h s.I

/-- Qualitative load requirements. -/
structure Proper (l : Load) : Prop where
  ν : HistOn l.ν s.I
  σ : HistOn l.σ s.I
  H : Climate s l.H
  div : ∀ t ∈ s.I, coordDivergence (l.H t) = 0

/-- Wind used by the inviscid response model, at physical positions. -/
structure TestWind (p : CostBounds) (s : Schedule) (h : Wind) : Prop where
  climate : Climate s h
  gevrey : GevreyBound p.S s h (p.a 859)

/-- Spend by splitting off a soft wind, retaining qualitative
regularity; use the larger perimeter (`2`). -/
def Cost (k : ℕ) (F : Wind) (D : ℝ) : Prop :=
  ∃ g, Climate s g ∧ Split s c f 2 k F g D

/-- Base near nominal. -/
structure Weather (l : Load) : Prop extends Proper s l where
  visc : ∀ t ∈ s.I, |l.ν t * p.V ^ 2 - 1| ≤ VX.small (W p)
  speed : ∀ t ∈ s.I, |l.σ t - 1| ≤ VX.small (W p)
  ambient : Cost s c f 96 (l.H - s.H) (VX.small (W p))

/-- A load coefficient (order one or two): basic variation budget. -/
structure Variation (l : Load) : Prop extends Proper s l where
  visc : ∀ t ∈ s.I, |l.ν t| ≤ p.big 928.2
  speed : ∀ t ∈ s.I, |l.σ t| ≤ p.big 928.2
  ambient : Cost s c f 96 l.H (p.big 928.2)

/-- A triple of coefficients meeting the basic conditions. -/
structure Admits (l : Loadout) : Prop where
  base : Weather s c f l.A
  first : Variation s c f l.A₁
  second : Variation s c f l.A₂

/-- Additional unit tests on the **scaled** first variation load and model wind. -/
structure Target (b : Load) (h : Wind) : Prop where
  model : TestWind p s h
  visc : ∀ t ∈ s.I, |b.ν t * p.V ^ 2| ≤ p.a 859
  speed : ∀ t ∈ s.I, |b.σ t| ≤ VX.small (W p)
  ambient : Cost s c f 0 (b.H - h) (VX.small (W p))

/-! ## Direct launch and enrollment -/

/-- Permitted launch of an inviscid model. Compact in wall labels
(which are initial positions), `Ball` prices. -/
abbrev Impulse := Entry.Lead c

/-- Direct physical invocation using a registration and two variations.
For a prepared invocation we'll have a theorem providing this registration.
`d.u` = base physical launch, `d.v`, `d.w` first and second derivatives.
-/
abbrev Registered (R : Entry.Register) (d : RN.Start) :=
  R.Good c (W p) f.launch s.L d

/-- Optional hand for unit readout;
`π` is model launch, for the first variation scaled by `r`. -/
def Pairs (R : Entry.Register) (r : ℝ) (π : R3 → R3) : Prop :=
  |r| ≤ p.a 856 ∧ Entry.Hand c (W p) (r • R.first) π

lemma Pairs.impulse {R : Entry.Register} {r : ℝ} {π : R3 → R3}
    (h : Pairs c R r π) : Impulse c π :=
  h.2.toLead

/-- Pure direct invocation with an impulse:
base nominal launch, first variation the curl of the impulse, second zero. -/
def straight (π : R3 → R3) : RN.Start :=
  ⟨periodize s.L f.launch, periodize s.L (curl π), 0⟩

/-!
## The inviscid response model

Equation `eq:RN.model`, written in pullback momenta. The exact integral
equation here is with the staff motion, including pushforward of two-forms
by that specific motion (no assumption of exact volume preservation).
Projection is by the true free-space operator; the induced velocity and
vorticity comparison will also use its truncated periodic variant.

We freeze outside the interval. Solutions are smooth in space. The
response is unique and causal; in particular one can superpose, even
where that entails recombining variable gauges.
-/

/-- Films compact in the wall. -/
structure Strip (m : Wind) : Prop where
  good : Good m
  compact : c.wall.In 0 m

/-- Integrable for primitives. -/
def Reelable (a b : ℝ) (m : Wind) :=
  ∀ x, IntervalIntegrable (m · x) volume a b

/-- Exact impulse equation in label space.
`Cargo.drive` uses the supplied wind *plus* the projected velocity
induced by the placed momentum. `prim` is integration from entry up
to clipped time (in particular the launch is exact). -/
structure Played (π : R3 → R3) (h m : Wind) : Prop extends strip : Strip c m where
  integrable : Reelable f.a f.b (Cargo.drive f h m)
  eqn : m = (fun _ => π) + prim f.a f.b (Cargo.drive f h m)

/-- Selector. -/
def model (π : R3 → R3) (h : Wind) : Wind :=
  Classical.epsilon (Played c f π h)

/-- Physical curl of the placed momentum. -/
def zeta (m : Wind) : Wind := fun t => curl (Cargo.place f m t)

/-- Velocity induced by the model and wind. Free-space projection. -/
def inviscid (h m : Wind) : Wind := induced 0 h (zeta f m)

/-- Periodic curl for global comparisons. -/
def wave (m : Wind) : Wind := fun t => periodize s.L (zeta f m t)

/-- Periodic (truncated) version. -/
def incoming (h m : Wind) : Wind := induced s.L h (wave s f m)

/-- Cabin support (active wall slots). -/
def Aboard (π : R3 → R3) :=
  Function.support π ⊆ c.e '' Cargo.cabins c 1

/-- A priori bounds at model inputs. Sup bounds are inexpensive even for
the physical curl; derivatives potentially cost higher powers.
`Sharp` here is the Hölder packet-space auxiliary norm at spatial scale
V⁻¹ (itself just spatial, **no** bands). -/
structure Controlled (π : R3 → R3) (m : Wind) : Prop where
  sharp (t) : Sharp p 10 (m t) (p.a 940)
  placed (t) : Sharp p 10 (Cargo.place f m t) (p.a 940)
  zeta (t) : Sharp p 8 (zeta f m t) (p.a 940)
  support : Aboard c π → ∀ t, Aboard c (m t)

/-- A wind close in primitive for a pressure calibration.
Smooth in space and right-continuous. -/
structure Proxy (p : CostBounds) (s : Schedule) (h : Wind) (u : ℝ) (g : Wind) : Prop where
  regular : CxRPer ∞ s.L g s.I
  size : ∀ t ∈ s.I, ∀ x, ‖g t x‖ ≤ p.a 955
  voucher : u ∈ Icc (p.a 998) (p.x 1)
  close : ∀ t ∈ s.I, bcNorm 1 (fun x => ∫ v in s.a..t, g v x - h v x) ≤ (u ^ 20)⁻¹

/-- An exponentially accurate approximant. The same approximant
passes the pilot input test (including packet price) with every wind proxy. -/
structure Replica (π : R3 → R3) (h m n : Wind) : Prop where
  close (t x) : ‖m t x - n t x‖ ≤ (p.x 1.11)⁻¹
  placed (t x) : ‖Cargo.place f m t x - Cargo.place f n t x‖ ≤ (p.x 1.11)⁻¹
  loaded : ∀ {u g}, Proxy p s h u g → Cargo.Loaded c f u π g n

/-- External model API. Existence and bounds at priced inputs;
the identities and uniqueness use just qualitative criteria
on the model solution through `Played`. -/
structure Models : Prop where
  plays {π h} : Impulse c π → TestWind p s h → Played c f π h (model c f π h)
  controls {π h} : Impulse c π → TestWind p s h → Controlled c f π (model c f π h)
  aboard {π h} : Impulse c π → TestWind p s h → Aboard c π →
    ∃ n, Replica s c f π h (model c f π h) n
  whole {π h m} : Played c f π h m →
    ∀ t x, ‖x‖ ≤ s.L / 100 → incoming s f h m t x = inviscid f h m t x
  canonical {π h m} : Played c f π h m → m = model c f π h
  causal {π h m g n} : Played c f π h m → Played c f π g n →
    ∀ t ∈ s.I, EqOn h g (Icc s.a t) → m t = n t
  add {π h m σ g n} : Played c f π h m → Played c f σ g n →
    Played c f (π + σ) (h + g) (m + n)
  smul {π h m} (r : ℝ) : Played c f π h m → Played c f (r • π) (r • h) (r • m)
  zero : Played c f 0 0 0

/-!
## Movies and readings at fixed physical points

We organize as
* equation in integral form through second variation,
* identification as actual derivatives along quadratic chords,
* persistence estimates,
* unit comparison at fixed points and moments.

Everything is tested in physical coordinates of the chamber. We
use the quadratic **coefficient** convention; mixed derivatives
can also be tested by polarization. Even though the wind split,
impulse model launch, etc. need not be unique, the physical
solution and variations are actual chamber quantities.
-/

export Chamber.RHS (selfField)

def first (l : Loadout) (n : Movie) :=
  vel₁ s.L l.A n.w l.A₁ n.w₁

def second (l : Loadout) (n : Movie) :=
  vel₂ s.L l.A n.w l.A₁ n.w₁ l.A₂ n.w₂

/-- Strong in space, integral in time, including variations. -/
structure Plays (w F : Wind) : Prop where
  reg : CxPer 8 s.L w s.I
  div : ∀ t ∈ s.I, coordDivergence (w t) = 0
  integral (t) : t ∈ s.I → ∀ x, IntervalIntegrable (F · x) volume s.a t ∧
    w t x - w s.a x = ∫ r in s.a..t, F r x

/-- Common homogeneous part of each coefficient equation.
With forcing, gives exactly `RHS.rhs₀`, `rhs₁`, `rhs₂`, definitionally. -/
def baseEq (l : Loadout) (n : Movie) (w : Wind) : Wind :=
  fun t => l.A.ν t • coordLaplacian (w t) - lieTwo (vel s.L l.A n.w t) (w t)

/-- The movie solves the chamber equations with launch `d` through
two variations. While the entries of the movie are **coefficients**,
the entries of `d` are **derivatives** (so half in `begins`). -/
structure Reel (l : Loadout) (d : RN.Start) (n : Movie) : Prop where
  base : Plays s n.w (baseEq s l n n.w)
  first : Plays s n.w₁ (baseEq s l n n.w₁ + force₁ s.L l.A n.w l.A₁ n.w₁)
  second : Plays s n.w₂ (baseEq s l n n.w₂ + force₂ s.L l.A n.w l.A₁ n.w₁ l.A₂ n.w₂)
  begins : d.Of s n

/-- Quadratic load and data paths through the base, with prescribed coefficients. -/
def path (l : Loadout) := Paths.arc 0 l.A l.A₁ l.A₂

def data (d : RN.Start) := Paths.arc 0 d.u d.v ((2 : ℝ)⁻¹ • d.w)

def pathMotion (l : Loadout) (d : RN.Start) (r : ℝ) :=
  (path l r).run s.L s.a (data d r)

def pathVelocity (l : Loadout) (d : RN.Start) (r : ℝ) :=
  vel s.L (path l r) (pathMotion s l d r)

open scoped Topology FastNormed

/-- Coefficients through second order: take two derivatives
in BUC of every spatial order, uniformly in time. -/
structure Coefficients (g : ℝ → Wind) (w₀ w₁ w₂ : Wind) : Prop where
  base : EqOn w₀ (g 0) s.I
  nearby : ∃ S v w, IsOpen S ∧ 0 ∈ S ∧ Paths.Fields s.I S g v w ∧
    EqOn w₁ (v 0) s.I ∧ EqOn w₂ (w 0) s.I

/-- Smooth dependence recorded in full normed inputs around our base.
In particular along the chord, we have actual chamber solutions;
the coefficients are actual Taylor coefficients. -/
structure Actual (l : Loadout) (d : RN.Start) (n : Movie) : Prop where
  rep : ∀ k, ∃ q : Knobs ℝ k s.L, Knobs.Represents s.a s.b q l.A.ν l.A.σ l.A.H d.u
  works : ∀ k, 2 ≤ k → ∀ q : Knobs ℝ k s.L,
    Knobs.Represents s.a s.b q l.A.ν l.A.σ l.A.H d.u →
      ContDiffAt ℝ ∞ (Knobs.motion s.a s.b) q ∧ ∀ᶠ z in 𝓝 q, Knobs.Works s.a s.b z
  regular : ∀ᶠ r in 𝓝 (0 : ℝ),
    MildSpeedRegular ∞ s.L (path l r).ν (path l r).σ (path l r).H 0 s.a (data d r) s.b
  div : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ s.I, coordDivergence (pathMotion s l d r t) = 0
  unique : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ s.I, ∀ w : Wind, w s.a = data d r →
    CxPer 2 s.L w (Icc s.a t) →
    MildVorticityEquation (path l r).ν (vel s.L (path l r) w) 0 w (Icc s.a t) →
    EqOn w (pathMotion s l d r) (Icc s.a t)
  cx : CxPer ∞ s.L n.w s.I ∧ CxPer ∞ s.L n.w₁ s.I ∧ CxPer ∞ s.L n.w₂ s.I
  motion : Coefficients s (pathMotion s l d) n.w n.w₁ n.w₂
  velocity : Coefficients s (pathVelocity s l d) (vel s.L l.A n.w) (first s l n) (second s l n)

/-! ## Capturing motion -/

/-- A vorticity test with controlled cost and variation. -/
structure Probe (φ : Wind) : Prop where
  smooth : ∀ t ∈ s.I, SpatiallyPeriodic ∞ s.L (φ t)
  bound : ∀ t ∈ s.I, bcNorm 2 (φ t) ≤ 1
  varies : ∀ t ∈ s.I, ∀ u ∈ s.I, bcNorm 1 (φ t - φ u) ≤ |t - u|

/-- Moment bounds through values and Lipschitz seminorm. -/
structure Tracks (w : Wind) (D : ℝ) : Prop where
  size (φ) : Probe s φ → ∀ t ∈ s.I, |samplePair s.L (w t) (φ t)| ≤ D
  lip (φ) : Probe s φ → ∀ t ∈ s.I, ∀ u ∈ s.I,
    |samplePair s.L (w t) (φ t) - samplePair s.L (w u) (φ u)| ≤ D * |t - u|

/-- Basic power bounds. -/
structure Range (p : CostBounds) (s : Schedule) (w v : Wind) : Prop where
  vort : ∀ t ∈ s.I, bcNorm 6 (w t) ≤ p.big 930
  vel : ∀ t ∈ s.I, bcNorm 6 (v t) ≤ p.big 930
  varies : ∀ t ∈ s.I, ∀ u ∈ s.I, bcNorm 4 (w t - w u) ≤ p.big 930 * |t - u|

/-- Views of the base response. -/
structure Picture (a : Load) (w : Wind) : Prop where
  vorticity : ∀ t ∈ s.I, ∀ x, ‖w t x - s.w t x‖ ≤ (W p)⁻¹
  induced : ∀ t ∈ s.I, bcNorm 1 (biotSavart s.L (w t) - biotSavart s.L (s.w t)) ≤ (W p)⁻¹
  velocity : ∀ t ∈ s.I,
    JetBoundOn 1 1 1 (vel s.L a w t - nominal s t) (workspace c f t) (p.small 970)⁻¹
  moment : Tracks s (w - s.w) (p.small 980)⁻¹

/-- Views of the first response. `w` is scaled vorticity variation,
`v` scaled velocity variation. -/
structure Overlay (w v : Wind) (h m : Wind) : Prop where
  induced : ∀ t ∈ s.I, ∀ x,
    ‖biotSavart s.L (w t) x - biotSavart s.L (wave s f m t) x‖ ≤ (p.small 980)⁻¹
  velocity : ∀ t ∈ s.I, ∀ x ∈ workspace c f t,
    ‖v t x - incoming s f h m t x‖ ≤ (p.small 980)⁻¹
  moment : Tracks s (w - wave s f m) (p.small 980)⁻¹

/-- Estimates at the basic admission level. -/
structure Captures (l : Loadout) (n : Movie) : Prop where
  base : Range p s n.w (vel s.L l.A n.w)
  first : Range p s n.w₁ (first s l n)
  second : Range p s n.w₂ (second s l n)
  tails : RN.Tails s c f n
  picture : Picture s c f l.A n.w

/-- Unit first variation readings: compare with the exact model for
every test passing the launch/target requirements. -/
def Reads (l : Loadout) (R : Entry.Register) (n : Movie) : Prop :=
  ∀ ⦃r π h⦄, Pairs c R r π → Target s c f (r • l.A₁) h →
    Overlay s c f (r • n.w₁) (r • first s l n) h (model c f π h)

/-- **Persistence** in one prepared chamber.
Combine with `Ticketed` to use the outputs of Paper I; or use
registered launches directly, including the canonical `straight` launch.
-/
structure Persistent : Prop where
  reference : Reference s c f
  jac : c.Jac
  models : Models s c f
  direct {π} : Impulse c π → ∃ R, Registered s c f R (straight s f π) ∧ Pairs c R 1 π
  relaunch {R₀ : Entry.Register} : R₀.Core c (W p) f.launch →
    ∀ {u}, RN.Start.One s.L c R₀.X R₀.ξ u → ∀ {π}, Impulse c π →
      ∃ R, Registered s c f R ⟨u, periodize s.L (carry R₀.X (curl π)), 0⟩ ∧ Pairs c R 1 π
  solve {l R d} : Admits s c f l → Registered s c f R d →
    ∃ n, Reel s l d n ∧ Actual s l d n ∧ Captures s c f l n ∧ Reads s c f l R n

/-!
## Entry after the Paper I preparation

We use prepared-layer guests, i.e. physical launches at entry and an
Euler echo, with the Exhibit ledger of Paper I and the tail requirement
(also smoothness, solenoidality and jet bounds as in `Entry.Guest`). The
`Exhibit` contains slots for a viscous preparation, but for these calls
it's endpoint launches we use to start persistence.
A seam with the preparation via the Echo *base* target gives alignment
of that Euler launch with ours at high accuracy, and (crucially) pairs
the actual launch with a model-response launch, for all such guests (no
constraint matching some prescribed Euler **tangent**). We will also
use a separate prescription of echo tangent to calibrate the response.
-/

open LayerGeneration VortexLayer

structure Booking where
  scan : Scan
  echo : Scan
  ε : ℝ
  x : Exhibit

/-- A guest requesting entry after preparation with base echo matching the target. -/
structure Booking.OK (b : LayerGeneration.TierBudgets) (P : Plan) (Λ : Carriers)
    (c : Camera p) (base : R3 → ℝ) (k : Booking) : Prop where
  guest : Entry.Guest c b P Λ 500 (W p) k.ε k.scan k.echo k.x
  load : profile Λ k.echo.base.f = base
  zero : ∀ t ∈ P.deep, k.echo.base.w t = 0

def launch (k : Booking) : RN.Start :=
  RN.Start.atTime s.a k.x.C

/-- Match model launch with the scaled tangent potential from the echo. -/
def Close (p : ChamberPackets.CostBounds) (s : Schedule) (k : Booking) (r : ℝ) (π : R3 → R3) : Prop :=
  JetBoundOn 200 1 1 (π - r • k.x.E.π s.a) (cube 0 s.L) (p.big 5000)⁻¹

/-- A registered booking with successful pairing and comparison to echo
for this model launch. -/
def Qualified (k : Booking) (r : ℝ) (π : R3 → R3) : Prop :=
  ∃ R, Registered s c f R (launch s k) ∧ Pairs c R r π ∧ Close p s k r π

/-- Alignment with nominal launch, and a registration with
pairing available at every allowed first variation scaling. -/
def Seat (k : Booking) : Prop :=
  (∀ x ∈ cube 0 s.L, ‖f.launch x - k.x.E.ω s.a x‖ ≤ (p.big 5000)⁻¹) ∧
    ∃ R, Registered s c f R (launch s k) ∧
      ∀ r, |r| ≤ p.a 856 → ∃ π, Pairs c R r π ∧ Close p s k r π

/-- Tickets for `Persistent` for **all** bookings in this setup. -/
structure Ticketed (b : LayerGeneration.TierBudgets)
    (P : Plan) (Λ : Carriers) (base : R3 → ℝ) : Prop where
  a : s.a = P.f
  L : s.L = P.L
  seat {k} : Booking.OK b P Λ c base k → Seat s c f k

end PressureFeedback.ChamberPersistence

end

end OAI.MathematicalPhysics.NavierStokes
