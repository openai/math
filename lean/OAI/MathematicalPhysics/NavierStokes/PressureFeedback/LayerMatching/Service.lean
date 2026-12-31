module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Base
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeHarmonicGrading


open OAI.Analysis.AsymptoticField AnalyticDisc
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LayerMatching

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Estate

Take the pure commanded trajectory `S` as given. We need:

* placement, potential-flow behaviour of the incident velocity through
  the image, volumetric and anisotropic Jacobian estimates,
* a fixed petite-width ledger through the labels, with the pure motion
  controlled there, including relative control over pairs for use with
  the kernel,
* a budget `p` for signal, oscillator and auxiliary costs on this piece,
  with large powers to spare against the depth.

Coordinates for the motion ledger, cap and currents are Pilot style:
spacetime pairs, label arguments, physical values (except for
incident velocity H itself, a physical-space field).
-/

/-- Data of a deep leg; see `Estate.OK`. Rates `bt` and prices `g`, `p` are
logarithmic. `d` itself is a valuation, not a logarithm. -/
structure Estate where
  U : Set 𝓡
  start : 𝓡
  bt : ℝ
  Ω : Set AsymptoticVector3
  K : Set AsymptoticVector3
  dx : AsymptoticVector3
  S : 𝓡 × AsymptoticVector3 → AsymptoticVector3
  H : 𝓡 × AsymptoticVector3 → AsymptoticVector3
  d : ℝ
  g : ℝ
  p : ℝ

namespace Estate
variable (E : Estate)

/-- Domain, core, temporal widths and ledger. -/
def dom := E.U ×ˢ E.Ω
def core := E.U ×ˢ E.K

def clock : MovingDomain.Clock where
  dom := E.U
  span _ := Real.exp (-E.bt)
  width _ := {w | ‖w‖ < Real.exp (-E.bt)}

def L : MovingDomain.Ledger AsymptoticVector3 where
  clock := E.clock
  cap _ x := E.dx * x
  dom := E.dom

def dirs : Set (𝓡 × AsymptoticVector3) := E.L.dirs E.start
def xdirs : Set AsymptoticVector3 := {x | ‖E.dx * x‖ ≤ 1}

/-- Published allowance for overhead on this leg. -/
abbrev fee := Real.exp (10 ^ 70 * E.p)

/-- Depth-normalized frame of a motion. -/
def bar (Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3)
    (p : 𝓡 × AsymptoticVector3) : AsymptoticMatrix3 :=
  Geo.bar E.d (MovingDomain.frame Y p)

/-- Amplify the vertical component of a label vector by depth cubed. -/
def stretch : AsymptoticMatrix3 :=
  Matrix.diagonal ![1, 1, Geo.rod E.d ^ 3]

/-- Admission test. `g` is for pure geometry; `p` can also pay spatial
derivatives (with depth diagonal), and more expensive wave costs later.
Pairs checked after a common shift of both labels and one common time.
-/
structure OK : Prop where
  open_U : OpenRep E.U
  ord : E.U.OrdConnected
  start : E.start ∈ E.U
  span : ∀ t ∈ E.U, ‖t - E.start‖ ≤ 1
  stable_U {t s} : t ∈ E.U → ‖s‖ ≤ Real.exp (-E.bt) → t + s ∈ E.U
  open_Ω : OpenRep E.Ω
  stable_Ω {x y} : x ∈ E.Ω → ‖E.dx * y‖ < 1 → x + y ∈ E.Ω
  stable_K {x y} : x ∈ E.K → ‖E.dx * y‖ < 1 → x + y ∈ E.K
  inset : MovingDomain.Inset E.Ω E.K
  size : ∀ x ∈ E.Ω, ‖x‖ ≤ Real.exp E.g
  bt : 0 ≤ E.bt
  dx (i) : 0 < E.dx i
  g : 0 < E.g
  time_cost : E.bt ≤ E.g
  room : 100 * E.g ≤ E.p
  depth : Real.exp (10 ^ 120 * E.p) < E.d
  horiz (i) : i ≠ 2 → ‖E.dx i‖ ≤ Real.exp E.p
  vert : ‖E.dx 2‖ ≤ E.d ^ 2 * Real.exp E.p
  move : MovingDomain.Move E.dom E.S
  incident (p) : p ∈ E.dom → MovingDomain.dot E.S p = E.H (MovingDomain.along E.S p)
  nocurl (p) : p ∈ E.dom → MovingDomain.curlY E.S (MovingDomain.dot E.S) p = 0
  bar (p) : p ∈ E.dom → ‖E.bar E.S p‖ ≤ Real.exp E.g
  jet (p) : p ∈ E.dom → JetBound E.dirs E.S p 1
  pair {t x y} : t ∈ E.U → x ∈ E.Ω → y ∈ E.Ω →
    JetBound E.dirs (fun p => E.S (p.1, x + p.2) - E.S (p.1, y + p.2)) (t, 0)
      ‖E.S (t, x) - E.S (t, y)‖

end Estate

section
/-!
## Hull and pose

Paper III RE.m: the local piece on a leg. Use a compact
**pre-velocity** (apply Leray to get the self field driving the
root). The root is a small label reindex of the pure trajectory. These
data, called the hull here, are relatively slow and through fixed rates
for the leg. A pose is an actual Euler trajectory; it can be much
faster in label. It still uses that hull for its exterior, and equals
the root off the core.

The plain launch service takes a scalar plane potential `π` alone;
no stress is needed and the pose is
the root itself. This version can also do an axial-lit prefix (needed
on replay). It does not require a score or an aperture.
-/

local notation "dt" => MovingDomain.dot

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Pot" => AsymptoticVector3 → 𝓡

/-- Basic slow launch (potential with dz understood). -/
structure Estate.Seed (E : Estate) (π : Pot) : Prop where
  reg : RegularOn π E.Ω
  inside : MovingDomain.Inside E.Ω E.K π
  jet : ∀ x ∈ E.Ω, JetBound E.xdirs π x (Real.exp E.p)

/-- Root data: compact pre-velocity in pure labels, reindex, and inverse. -/
structure Hull where
  w : ST → AsymptoticVector3
  Q : ST → AsymptoticVector3
  rev : ST → AsymptoticVector3

namespace Estate
variable (E : Estate)

def root (h : Hull) : ST → AsymptoticVector3 := E.S ∘ MovingDomain.along h.Q

/-- Self field generated by a pre-velocity. -/
def selfField (w : ST → AsymptoticVector3) (p : ST) :=
  NearlyInternal.cLeray (MovingDomain.freeze (MovingDomain.put2 E.dom E.S w) p.1) p.2

def selfAlong (w : ST → AsymptoticVector3) := E.selfField w ∘ MovingDomain.along E.S

def wind (h : Hull) := E.selfField h.w
def v (h : Hull) := E.selfAlong h.w

def windLabel (h : Hull) (p : ST) :=
  (MovingDomain.frame E.S p)⁻¹ *ᵥ E.v h p

/-- Spatial slice of the physical domain. -/
def range (t : 𝓡) := MovingDomain.freeze E.S t '' E.Ω

/-- Amplified displacement for a relabeling. -/
def offset (Q : ST → AsymptoticVector3) (p : ST) :=
  E.stretch *ᵥ (Q p - p.2)

/-- Linear pre-velocity, by cotangent advection of the potential. -/
def drift (π : Pot) (p : ST) :=
  ((MovingDomain.frame E.S p)⁻¹)ᵀ *ᵥ (π p.2 • asymptoticUnitVec 2)

/-- Jet through the leg. -/
def Jet {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (f : ST → X) (A : ℝ) : Prop :=
  ∀ p ∈ E.dom, JetBound E.dirs f p A

/-- Movements priced relative to pure. -/
structure Close (Y : ST → AsymptoticVector3) : Prop where
  size : ∀ p ∈ E.dom, ‖Y p‖ ≤ 1
  y : ∀ p ∈ E.dom, ‖(Y - E.S) p‖ ≤ E.fee / E.d ^ 2
  frame : ∀ p ∈ E.dom, ‖(E.bar Y - E.bar E.S) p‖ ≤ E.fee / E.d
  pair {t x y} : t ∈ E.U → x ∈ E.Ω → y ∈ E.Ω →
    ‖(Y - E.S) (t, x) - (Y - E.S) (t, y)‖ ≤
      (E.fee / E.d) * ‖E.S (t, x) - E.S (t, y)‖

/-- More precise fees when the slow input is especially small.
`B` can substantially undercut the leg allowance. Needed in
particular for passive labels. -/
structure Trim (h : Hull) (B : ℝ) : Prop where
  w : E.Jet h.w (B / E.d ^ 2)
  v : E.Jet (E.v h) (B / E.d ^ 2)
  q : E.Jet (E.offset h.Q) (B / E.d)
  rev : E.Jet (E.offset h.rev) (B / E.d)

/-- Root and prices over a slow launch. -/
structure Kept (π : Pot) (h : Hull) : Prop where
  inside : MovingDomain.Inside E.dom E.core h.w
  reg : RegularOn h.w E.dom
  move : MovingDomain.Move E.dom h.Q
  rev : RegularOn h.rev E.dom
  q : MapsTo (MovingDomain.along h.Q) E.dom E.dom
  back : MapsTo (MovingDomain.along h.rev) E.dom E.dom
  inv {t} : t ∈ E.U → InvOn (MovingDomain.freeze h.rev t) (MovingDomain.freeze h.Q t) E.Ω E.Ω
  start : ∀ x ∈ E.Ω, h.Q (E.start, x) = x
  ode : EqOn (dt h.Q) (E.windLabel h ∘ MovingDomain.along h.Q) E.dom
  trim {M : ℝ} : 1 ≤ M → (∀ x ∈ E.Ω, ‖π x‖ ≤ M) → E.Trim h (M * Real.exp (20 * E.g))
  fee : E.Trim h E.fee
  drift : E.Jet (h.w - E.drift π) (E.fee / E.d ^ 3)
  y : E.Jet (E.root h - E.S) (E.fee / E.d ^ 2)
  bar : E.Jet (E.bar (E.root h) - E.bar E.S) (E.fee / E.d)
  close : E.Close (E.root h)

/-- Euler placement over the hull. In the wave application `π` here
includes oscillatory launch potentials. -/
structure Pose (π : Pot) (h : Hull) (Y : ST → AsymptoticVector3) : Prop where
  euler : MovingDomain.Euler E.dom E.core Y (E.H ∘ MovingDomain.along Y) 0
  launch : MovingDomain.Starts E.dom Y (dt Y) E.start (fun x => π x • asymptoticUnitVec 2)
  start : ∀ x ∈ E.Ω, Y (E.start, x) = E.S (E.start, x)
  image {t} : t ∈ E.U → MovingDomain.freeze Y t '' E.Ω = E.range t
  exterior {t y} : t ∈ E.U → y ∉ E.range t →
    MovingDomain.glow E.dom Y (dt Y) (t, y) = E.wind h (t, y)
  passive : EqOn Y (E.root h) (E.dom \ E.core)
  close : E.Close Y

/-- Testing along an analytic disc in launch data. -/
structure Plot (h : 𝓡 → Hull) : Prop where
  w : ∀ p ∈ E.dom, Disc (fun z => (h z).w p)
  q : ∀ p ∈ E.dom, Disc (fun z => (h z).Q p)
  root : ∀ p ∈ E.dom, Disc (fun z => E.root (h z) p)

/-- Unperturbed hull. -/
structure Still (h : Hull) : Prop where
  w : EqOn h.w 0 E.dom
  root : EqOn (E.root h) E.S E.dom

/-! ## Plain launch -/

/-- An applicable illumination. The axis width here can be larger
than allowed by spatial rates of the ledger itself. -/
structure Light (s : Sky AsymptoticVector3) : Prop where
  dom : s.dom = E.Ω
  launch : s.color.launch = E.start
  gate : s.color.gate ∈ E.U
  stable : s.Stable
  awake : Awake s E.S

structure Shines (s : Sky AsymptoticVector3) (h : Hull) : Prop where
  w : Lit s h.w
  v : Lit s (E.v h)
  awake : Awake s (E.root h)
  self : Lit s (E.wind h ∘ MovingDomain.along (E.root h))

structure Plain (π : Pot) (h : Hull) : Prop where
  kept : E.Kept π h
  pose : E.Pose π h (E.root h)
  wind {t} : t ∈ E.U → ∀ y, MovingDomain.glow E.dom (E.root h)
    (dt (E.root h)) (t, y) = E.wind h (t, y)
  still : EqOn π 0 E.Ω → E.Still h
  light {s} : E.Light s → Lit s (π ∘ Prod.snd) → E.Shines s h

structure PlainService (f : Pot → Hull) : Prop where
  plain {π} : E.Seed π → E.Plain π (f π)
  plot {π : 𝓡 → Pot} :
    (∀ z, ‖z‖ < 1 → E.Seed (π z)) →
    (∀ x ∈ E.Ω, Disc (fun z => π z x)) → E.Plot (f ∘ π)

end Estate

/-- Deep leg service without waves. -/
class PlainTheory : Prop where
  service [Scale] {E : Estate} : E.OK → ∃ f, E.PlainService f

end

open PressureFeedback NonlinearStack

section
/-!
## Warrants

On a short piece launched still very deep, no growing leading modes
are needed for the slot inversion. But we need a frequency test at
each slot. This file specifies the test. The *crew* price can be
local to the slot; `Warrant` combines with wavelength separation and
slow costs. It is static and may be reused on many different pieces,
as long as the depth and rates tests hold each time. Thus in the
first E/P construction, with some delicate wavelength separation
requirements, local pieces of rather different depths don't impose
conflicting precisions.

Keep separate the pitch test for **matching** two launches: that
other test does not know about elimination slots, while the frequency
test here does.
-/

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

/-- Multiplier to apply to a component bound: vertical gradients
can pay also depth cubed. -/
def load (D : ℝ) (j : Fin 3) : ℝ := if j = 2 then D ^ 3 else 1

variable (b : Banner I J)

/-- Slot wave covector at a frequency (supported in one slot). -/
def pitch (i : Slot J) (m : I → 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  b.ell i.castSucc • ∑ k, m k • b.grad k x

/-- Frequency permitted at a prefix angle. Its character must
respect *all* shifts mandated by the gate there. -/
def Licensed (i : Slot J) (m : I → 𝓡) (x : AsymptoticVector3) (θ : I → 𝓡) : Prop :=
  ∀ a, (x, θ) ∈ b.gate i a → m ⬝ᵥ a ∈ cInt

/-- Tests with slot price `c`. -/
structure Crew (D : ℝ) (i : Slot J) (c : ℝ) : Prop where
  angle (k) : b.slot k = i → ‖b.da k‖ ≤ Real.exp c
  grad (k) : b.slot k = i → ∀ x ∈ b.W, ∀ j,
    ‖b.ell i.castSucc * b.grad k x j‖ ≤ Real.exp c * load D j
  variation (k) : b.slot k = i → ∀ x ∈ b.W, ∀ y : AsymptoticVector3, ‖b.dx * (y - x)‖ < 1 → ∀ j,
    ‖b.ell i.castSucc * (b.grad k y j - b.grad k x j)‖ ≤ Real.exp (-100 * c) * load D j
  /-- A horizontal component is large for the permitted modes,
  where "horizontal" means in the plane of the first two coordinates.
  We needn't test outside the core. -/
  min_pitch (m) : m ≠ 0 → (∀ k, m k ∈ cInt) → (∀ k, b.slot k ≠ i → m k = 0) →
    (∀ k, ‖m k‖ ≤ ‖b.da k‖) →
    ∀ x ∈ b.core, ∀ θ, Licensed b i m x θ →
      ∃ j, j ≠ 2 ∧ Real.exp (-c) ≤ ‖pitch b i m x j‖

/-- A static warrant. `D`: minimum depth in valuation units. `g`, `p`:
logarithmic geometry and service prices as on the estate.
Wavelength separation can be witnessed by any terms (e.g. used at
a different schedule with this same banner); solver may reprice. -/
structure Warrant (D g p : ℝ) : Prop where
  ok : b.OK
  open_W : OpenRep b.W
  inset : MovingDomain.Inset b.W b.core
  angles : Fintype.card I ≤ 128
  slots : J < 128
  dx (j) : 1 ≤ ‖b.dx j‖
  da (k) : 1 ≤ ‖b.da k‖
  D_pos : 0 < D
  ell (i) : ‖b.ell i‖ ≤ 1
  terms : ∃ t : Terms J, t.OK ∧ t.ell = b.ell ∧
    (∀ i : Slot J, b.Slow b.dx 1 i (t.a i.castSucc)) ∧
    ∀ i, ∃ c : ℝ, g ≤ c ∧ 100000 * c ≤ t.p i ∧ 100000 * c ≤ p ∧ Crew b D i c

/-- Using the banner at this leg. -/
structure Pass (E : Estate) : Prop where
  sub : b.W ⊆ E.Ω
  support : b.core ⊆ E.K
  rates (j) : ‖b.dx j‖ ≤ ‖E.dx j‖
  horiz (j) : j ≠ 2 → ‖E.dx j‖ = ‖b.dx j‖
  warrant : ∃ D, D ≤ E.d ∧ Warrant b D E.g E.p

end

/-! ## Service with waves

Index a launch by a slow plane potential plus a list of angle
amplitudes, and by a cut
(length of slot prefix to launch). `Service` promises a dependence of
the lift and the hull on these inputs, with price, analytic discs and
prefix-comparison estimates even many wavelengths down. See `Warrant`
for frequency hypotheses. On this deep short piece the hull suffices
for computing exterior velocity at every cut.

-/

/-- Launch data as functions on natural coordinates. -/
structure Cast (I : Type) (J : ℕ) where
  π : AsymptoticVector3 → 𝓡
  m : Banner.Choir I J

/-- Player. `Y` is in natural angles (NOT angle offsets).
`F` is the scaled frame after substitution, still expressed
as a function of natural angles. `q` is an auxiliary reindex. -/
structure Player (I : Type) where
  h : Hull
  Y : SymbolAlgebra.Pt I → AsymptoticVector3
  F : SymbolAlgebra.Pt I → AsymptoticMatrix3
  q : SymbolAlgebra.Pt I → AsymptoticVector3

variable {I : Type} {J : ℕ}

/-- Same launch data up to cut. -/
def Same (j : Node J) (c c' : Cast I J) : Prop :=
  c.π = c'.π ∧ ∀ i : Slot J, i.succ ≤ j → c.m i = c'.m i

/-- Potential, in section with offset β.
The sum of slot potentials is padded by zero. -/
def potential (b : Banner I J) (j : Node J) (c : Cast I J)
    (β : I → 𝓡) : AsymptoticVector3 → 𝓡 :=
  fun x => b.total c.π c.m j (x, b.theta x + β)

variable [Fintype I] [DecidableEq I]

variable (E : Estate) (b : Banner I J) (j : Node J)

/-- Valid launch, only testing slots in the prefix. -/
structure Valid (c : Cast I J) : Prop where
  seed : E.Seed c.π
  loud : b.Loud c.m j (Real.exp E.p)

/-- Valid disc. -/
structure Trial (c : 𝓡 → Cast I J) : Prop where
  valid : ∀ z, ‖z‖ < 1 → Valid E b j (c z)
  π : ∀ x ∈ E.Ω, Disc (fun z => (c z).π x)
  m : ∀ i : Slot J, i.succ ≤ j → ∀ x ∈ b.S, Disc (fun z => (c z).m i x)

/-- Coordinate conventions through all labels. -/
def Estate.stage : World I where
  U := E.U
  W := E.Ω
  start := E.start
  bt := E.bt
  dx := E.dx
  da := b.da

/-- Prefix-angle and aperture assertions in addition to regularity,
periodicity and rates through the full stage. -/
structure Played {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] (f : SymbolAlgebra.Pt I → X) : Prop
    extends (E.stage b).Nice f where
  early : ∀ t ∈ E.U, ∀ x ∈ E.Ω, ∀ θ θ' : I → 𝓡,
    (∀ k, (b.slot k).castSucc < j → θ k = θ' k) →
    f (t, x, θ) = f (t, x, θ')
  gated : ∀ t ∈ E.U, ∀ x ∈ b.W, ∀ θ i a, (x, θ) ∈ b.gate i a →
    f (t, x, θ + a) = f (t, x, θ)

/-- Conclusions for one launch. Use `pose.close` for absolute
position and scaled frame prices (rates through `played*`). -/
structure Earned (c : Cast I J) (r : Player I) : Prop where
  kept : E.Kept c.π r.h
  pose (β) : E.Pose (potential b j c β) r.h (sample b.theta β r.Y)
  frame (β) : EqOn (sample b.theta β r.F)
    (E.bar (sample b.theta β r.Y)) E.dom
  playedY : Played E b j r.Y
  playedF : Played E b j r.F
  quiet : ∀ p ∈ (E.stage b).S, p.2.1 ∉ b.core →
    r.Y p = E.root r.h (p.1, p.2.1)
  empty : j = 0 → EqOn r.Y (aside (E.root r.h)) (E.stage b).S
  still : j = 0 → EqOn c.π 0 E.Ω → E.Still r.h
  regQ : RegularOn r.q (E.stage b).S
  in_Ω : ∀ p ∈ (E.stage b).S, r.q p ∈ E.Ω
  position : ∀ p ∈ (E.stage b).S, r.Y p = E.S (p.1, r.q p)
  displacement : ∀ p ∈ (E.stage b).S,
    JetBound (E.stage b).dirs (fun x => r.q x - x.2.1) p (E.fee / E.d)

/-- Change on issuing more slots after the cut. The hull source
changes at *second* order in wavelength. -/
structure Upgrade (r r' : Player I) : Prop where
  w : E.Jet (r'.h.w - r.h.w) (‖b.ell j‖ ^ 2 * E.fee / E.d ^ 3)
  position : ∀ p ∈ (E.stage b).S,
    ‖r'.Y p - r.Y p‖ ≤ ‖b.ell j‖ * E.fee / E.d ^ 2

structure Recital (r : 𝓡 → Player I) : Prop where
  plot : E.Plot (fun z => (r z).h)
  y : ∀ p ∈ (E.stage b).S, Disc (fun z => (r z).Y p)
  q : ∀ p ∈ (E.stage b).S, Disc (fun z => (r z).q p)

/-! ### Probes and statement -/

/-- Scalar tests of the fitted label, controlled through label widths.
Thus also for instance one component of a conversion of those labels
through a split map. -/
def Estate.Reader (f : AsymptoticVector3 → 𝓡) : Prop :=
  RegularOn f E.Ω ∧ ∃ A, ∀ x ∈ E.Ω, JetBound E.xdirs f x A

structure Shaded (j : Node J) (k : I) (c : 𝓡 → Cast I J) : Prop
    extends Trial E b j c where
  even : ∀ z, ‖z‖ < 1 → EqOn (c (-z)).π (c z).π E.Ω
  shade : ∀ i : Slot J, i.succ ≤ j → ∀ x ∈ b.W, ∀ θ : I → 𝓡,
    Asymptotic.Prism (fun z ξ => (c z).m i (x, θ + Pi.single k ξ))

structure Tinted (k : I) (r : 𝓡 → Player I) : Prop where
  w : ∀ z, ‖z‖ < 1 → EqOn (r (-z)).h.w (r z).h.w E.dom
  y : ∀ t ∈ E.U, ∀ x ∈ E.Ω, ∀ (θ : I → 𝓡) i,
    Asymptotic.Prism (fun z ξ => (r z).Y (t, x, θ + Pi.single k ξ) i)
  q : ∀ t ∈ E.U, ∀ x ∈ E.Ω, ∀ (θ : I → 𝓡) i,
    Asymptotic.Prism (fun z ξ => (r z).q (t, x, θ + Pi.single k ξ) i)
  read : ∀ t ∈ E.U, ∀ x ∈ E.Ω, ∀ θ : I → 𝓡,
    ∀ f, E.Reader f → Asymptotic.Prism (fun z ξ => f ((r z).q (t, x, θ + Pi.single k ξ)))

/-- Solving on one piece, parametrically. -/
structure Service (f : Node J → Cast I J → Player I) : Prop where
  play {j c} : Valid E b j c → Earned E b j c (f j c)
  same {j c c'} : Same j c c' → f j c = f j c'
  upgrade {j j' c c'} : j ≤ j' → Valid E b j c → Valid E b j' c' →
    Same j c c' → Upgrade E b j (f j c) (f j' c')
  recital {j c} : Trial E b j c → Recital E b (f j ∘ c)
  tinted {j k c} : LayerMatching.Shaded E b j k c → LayerMatching.Tinted E k (f j ∘ c)

class ServiceTheory : Prop where
  offer [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
      {E : Estate} {b : Banner I J} :
    E.OK → Pass b E → ∃ f, LayerMatching.Service E b f

end PressureFeedback.LayerMatching

end

end OAI.MathematicalPhysics.NavierStokes
