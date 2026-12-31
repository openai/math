module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Advance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.LayerRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Stages of propagation, ADg–ADi

Definitions to modularize the construction in the layer argument.

We use independent variables (U, depth, angle), assembled into tags t as
in `Rig`, through most of the argument:

* U in core units.
* depth = X or Z; generally nonnegative.
* angle labels rays from a reference congruence.
* q: Cartesian coordinates in PEC, either for the incident or reflecting
  evolution.
* p: macro (canvas) coordinates.

We perform analysis first at bounded U and X; then at bounded U and Z.
Even in the PEC solves we retain estimates for full derivatives on tag
space. The boost metric G is in Cartesian components, so that the
equations use the same machinery, and the limits are especially transparent.

Most estimates for D = divided Weyl use just *positive* depth; the exact
metric is regular through depth zero too. This allows some flexibility in
making smooth extensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter
open Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Settings -/

/-- Standard parameters for a window. -/
structure Plan where
  w : Window
  C : ℝ
  b₀ : ℝ
  δ : ℝ
  η : ℝ
  D : ℝ

namespace Plan
variable (L : Plan)

/-- Early intercept / guard parameter. -/
def a := L.b₀ + 3

/-- Incident bottom graph. -/
def b (x : ℝ) := L.b₀ + 2 * L.C ^ 2 * x

/-- Unsloped top. -/
def high (s : ℝ) (θ : V 3) := L.w.hi θ + s * L.δ

structure Ok (k : ℕ) : Prop where
  window : L.w.Ok k
  C : 1 < L.C
  early : L.b 0.35 < L.w.early - 100
  late (θ : V 3) : rad θ = 1 → L.w.hi θ + L.w.gap + 100 < L.b 0.45
  pos : 0 < L.δ
  small : L.δ < 1
  gap : 100 * L.δ < L.w.gap
  long (θ : V 3) : rad θ = 1 → L.w.hi θ + L.w.gap + 100 < L.a + L.D
  tilt : 0 < L.η
  slack : L.η * L.D ≤ L.δ

/-- Spacelike top for the incident solve. -/
def upper (s : ℝ) (t : V 4) := L.high s (angle t) + L.δ * depth t

/-- Collar at the incident bottom. -/
def ledge : Set (V 4) :=
  {t | depth t ∈ Icc 0 0.46 ∧ |t 0 - L.b (depth t)| ≤ 1 ∧ t 0 ≤ L.upper 80 t}

/-- Second PEC time, measured from guard. -/
def lateTime (t : V 4) := t 0 - L.a - depth t

/-- Under a tilted spacelike ceiling, for the reflecting solve. -/
def low (s : ℝ) (t : V 4) : Prop :=
  t 0 + L.η * L.lateTime t ≤ L.high s (angle t)

/-- Reflecting solve domain. -/
def chamber : Set (V 4) :=
  {t | 0 ≤ depth t ∧ 0 ≤ L.lateTime t ∧ L.low 16 t}

/-- Collar at its bottom. -/
def sill : Set (V 4) :=
  {t | 0 ≤ depth t ∧ |L.lateTime t| ≤ 1 / 2 ∧ L.low 32 t}

def first : Rig := ⟨L.C, (2 * L.C)⁻¹, L.b₀⟩
def last : Rig := ⟨1, 1, L.a⟩

end Plan

/-! ## Charts -/

/-- Depth normalization μ (`depth = μ cot x`), angular scale α, frame
and cosmological parameter κ = (α μ)². -/
structure Boost where
  rig : Rig
  α : ℝ
  μ : ℝ
  κ : ℝ

/-- Navigation from the reference rays:
the point of the U=0 sheet in canvas coordinates, parametrized by
`x • θ`; spatial part a radius-preserving diffeomorphism on an annulus;
also its inverse (spatial). -/
structure Nav where
  shoot : V 3 → V 4
  back : V 3 → V 3

namespace Boost
variable (b : Boost)

def cast := b.rig.cast b.α
def tag := b.rig.tag b.α
def Ω := b.rig.D b.α

def toDepth (x : ℝ) := b.μ * (Real.cos x / Real.sin x)
def toRadius (d : ℝ) := π / 2 - Real.arctan (d / b.μ)
def x (t : V 4) := b.toRadius (depth t)
def ray (t : V 4) := b.x t • angle t

/-- Reciprocal scale between boost and canvas compact metrics. -/
def stretch (p : V 4) := b.α * Real.sin (radius p)

/-- Compose with cast to evaluate as a function on tag space. -/
def atTag {E : Type*} (f : V 4 → E) (t : V 4) := f (b.cast t)

end Boost

section
variable [Request] [Design] [Moment]

def zeta := m * r0

def Plan.inc (L : Plan) : Boost := ⟨L.first, √eps, r0, zeta⟩
def Plan.ref (L : Plan) : Boost := ⟨L.last, m, m⁻¹, 1⟩

/-- Incident target through the guard. -/
def Plan.rise (L : Plan) : Set (V 4) :=
  {t | depth t ∈ Icc 0 0.46 ∧ L.b (depth t) ≤ t 0 ∧ t 0 ≤ L.upper 64 t ∧
    zeta * (t 0 - L.a - 1) ≤ depth t}

/-- Entry seam X as a function of U. -/
def startX (u : ℝ) := r0 * (Real.cos (2 * r0 - m * u) / Real.sin (2 * r0 - m * u))

def Nav.U (n : Nav) (p : V 4) := (p 0 - n.shoot (n.back (sp p)) 0) / m

namespace Boost
variable (b : Boost) (n : Nav)

def point (t : V 4) := n.shoot (b.ray t) + tx (m * t 0) 0
def locate (p : V 4) := label (n.U p) (b.toDepth (radius p)) (dir (n.back (sp p)))

def world (q : V 4) := b.point n (b.tag q)
def chart (p : V 4) := b.cast (b.locate n p)

/-- Compact metric in PEC coordinates. -/
def boost (g : Rep) (q : V 4) : Mat 4 4 :=
  ((b.stretch (b.world n q))⁻¹ ^ 2) • Coord.pullback (b.world n) g q

def restore (G : Rep) (p : V 4) : Mat 4 4 :=
  b.stretch p ^ 2 • Coord.pullback (b.chart n) G p

end Boost

/-- Layer → incident tag. -/
def zoom (t : V 4) := label (t 0) (zeta * depth t) (angle t)

namespace Plan
variable (L : Plan)

def switch (q : V 4) := L.inc.cast (zoom (L.ref.tag q))
def amplify (G : Rep) (q : V 4) := zeta⁻¹ • Coord.pullback L.switch G q

end Plan
end

/-! ## Local exactness -/

/-- Physical metric in chart units with conformal factor Ω. -/
def physical (Ω : V 4 → ℝ) (G : Rep) (q : V 4) := (Ω q)⁻¹ ^ 2 • G q

/-- Vacuum on the positive side near q; no boundary condition. -/
structure Sound (Ω : V 4 → ℝ) (κ : ℝ) (k : ℕ∞ω) (G : Rep) (q : V 4) : Prop where
  regular : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ k G y
  lorentz : ∀ᶠ y in 𝓝 q, Lorentz (G y)
  ricci : ∀ᶠ y in 𝓝 q, 0 < Ω y →
    Coord.ricci (physical Ω G) y = (-3 * κ) • physical Ω G y

namespace Boost
variable (b : Boost)

/-- Local exactness at a tag. -/
def Exact (k : ℕ∞ω) (G : Rep) (t : V 4) : Prop :=
  Sound b.Ω b.κ k G (b.cast t)

/-- Germ of equality (including wall, not through). -/
def Same (G H : Rep) (t : V 4) : Prop :=
  ∀ᶠ q in 𝓝 (b.cast t), 0 ≤ b.Ω q → G q = H q

/-- Conformal class of trace at the wall. -/
def Traces (G H : Rep) (t : V 4) : Prop :=
  ∀ᶠ q in 𝓝 (b.cast t), b.Ω q = 0 →
    ∃ c : ℝ, 0 < c ∧ ∀ v w, fderiv ℝ b.Ω q v = 0 → fderiv ℝ b.Ω q w = 0 →
      bil (G q) v w = c * bil (H q) v w

/-- Vanishing of Weyl along the rim near a tag. -/
def Edge (G : Rep) (t : V 4) : Prop :=
  ∀ᶠ q in 𝓝 (b.cast t), b.Ω q = 0 → Coord.weyl G q = 0

/-- Rescaled Weyl in PEC components (only used away from the wall). -/
def divided (G : Rep) (q : V 4) := (b.Ω q)⁻¹ • Coord.weyl G q

end Boost

/-! ## Plane profile -/

/-- Screen tensor embedded as purely spatial. -/
def transverse (R : Mat 3 3) : Mat 4 4 := pull R (jacmat sp 0)

/-- Plane-wave curvature with phase covector l. -/
def plane (l : V 4) (R : Mat 3 3) : T4 4 :=
  kulkarni (Matrix.of fun i j => l i * l j) (transverse R)

namespace Window
variable (w : Window)

/-- Incident radiation curvature in screen slots. -/
def R (u : ℝ) (θ : V 3) : Mat 3 3 :=
  (-1 / 2 : ℝ) • pd 0 w.news (tx u θ)

/-- Incident plus reflected wave in the layer. -/
def profile (t : V 4) : T4 4 :=
  plane (tx 1 (-angle t)) (w.R (t 0) (angle t)) +
  plane (tx 1 (angle t)) (w.R (t 0 - 2 * depth t) (angle t))

end Window

/-! ## Prerequisites for shooting -/

section
variable [Request] [Design] [Moment]

def box : Set (V 3) := {y | rad y ∈ Icc (1.96 * r0) (π / 2)}

structure Nav.Sound (n : Nav) : Prop where
  source (y : V 3) (hy : y ∈ box) : ∀ᶠ z in 𝓝 y,
    ContDiffAt ℝ ∞ n.shoot z ∧ radius (n.shoot z) = rad z ∧ n.back (sp (n.shoot z)) = z
  target (y : V 3) (hy : y ∈ box) : ∀ᶠ z in 𝓝 y,
    ContDiffAt ℝ ∞ n.back z ∧ rad (n.back z) = rad z ∧ sp (n.shoot (n.back z)) = z
  leg (y : V 3) (hy : y ∈ box) (hle : rad y ≤ 3.2 * r0) :
    n.shoot =ᶠ[𝓝 y] fun z => tx (rad z) z

end

variable [Request] [Design] [Scene]

structure Tame (n : Hy Nav) : Prop where
  sound : Ev (Nav.Sound n)
  jets (y : Hy (V 3)) (hy : Ev (y ∈ box)) :
    AllJetAt .base (M ^ (0.001 : ℝ)) (fun z => n.shoot z - tx (rad z) z) y

def Related (n n' : Hy Nav) : Prop :=
  ∀ y : Hy (V 3), Ev (rad y = π / 2) → ∀ r : ℝ, 0 < r → r < 1 →
    AllJetAt .base (m ^ r) (fun z => n.shoot z - n'.shoot z) y

/-! ## Estimates -/

structure ExteriorTag (t : Hy (V 4)) (t₀ : V 4) : Prop where
  near : Near (𝓝 t₀) t
  nonneg : Ev (0 ≤ depth t)

structure IncidentTag (t : Hy (V 4)) (t₀ : V 4) : Prop extends ExteriorTag t t₀ where
  upper : Ev (depth t ≤ 0.506)

namespace Plan
variable (L : Plan)

def IncEstimate (G : Hy Rep) : Prop :=
  ∀ t : Hy (V 4), ∀ t₀, IncidentTag t t₀ →
    AllJetAt P r0 (L.inc.atTag fun q => G q - eta 4) t

/-- Regular division through the incident wall. -/
structure Divides (G : Hy Rep) (R : Hy (V 4 → T4 4)) : Prop where
  divides (t : Hy (V 4)) (t₀) (ht : IncidentTag t t₀) :
    Ev (∀ᶠ q in 𝓝 (L.inc.cast t), ContDiffAt ℝ ∞ R q ∧
      (0 < L.inc.Ω q → R q = L.inc.divided G q))
  jets (t : Hy (V 4)) (t₀) (ht : IncidentTag t t₀) :
    AllJetAt P r0 (L.inc.atTag R) t

structure IncBase (G : Hy Rep) : Prop where
  sound (t : Hy (V 4)) (t₀) (ht : IncidentTag t t₀) :
    Ev (L.inc.Exact ∞ G t)
  edge (t : Hy (V 4)) (t₀) (ht : IncidentTag t t₀) :
    Ev (L.inc.Edge G t)
  metric : L.IncEstimate G

/-- Incident reference. -/
structure IncRef (G : Hy Rep) : Prop extends L.IncBase G where
  divisor : ∃ R : Hy (V 4 → T4 4), L.Divides G R

/-- Convergence in layer units, for background (test=0) and solution
(test=incident plus reflected profile). -/
structure Shows (k : ℕ) (G : Hy Rep) (t : Hy (V 4)) (t₀ : V 4)
    (test : V 4 → T4 4) : Prop where
  metric : NearJet k (L.ref.atTag G) (fun _ => eta 4) t t₀
  curvature (h : Ev (0 < depth t)) :
    NearJet k (L.ref.atTag fun q => (m ^ 2)⁻¹ • L.ref.divided G q) test t t₀

def LayerEstimate (G : Hy Rep) : Prop :=
  ∀ (t : Hy (V 4)) (t₀), ExteriorTag t t₀ → ∀ k : ℕ,
    NearJet k (L.ref.atTag G) (fun _ => eta 4) t t₀ ∧
    NearJet k (L.ref.atTag fun q => (m ^ 2)⁻¹ • Coord.weyl G q) (fun _ => 0) t t₀

structure LayerBase (G : Hy Rep) : Prop where
  sound (t : Hy (V 4)) (t₀) (ht : ExteriorTag t t₀) :
    Ev (L.ref.Exact ∞ G t)
  edge (t : Hy (V 4)) (t₀) (ht : ExteriorTag t t₀) :
    Ev (L.ref.Edge G t)
  estimate : L.LayerEstimate G

structure LayerLimit (G : Hy Rep) : Prop where
  sound (t : Hy (V 4)) (t₀) (ht : ExteriorTag t t₀) :
    Ev (L.ref.Exact ∞ G t)
  shows (t : Hy (V 4)) (t₀) (ht : ExteriorTag t t₀) (k : ℕ) :
    L.Shows k G t t₀ (fun _ => 0)

/-- Layer reference, with a marking for lifting through the rim. -/
structure LayerRef (G : Hy Rep) : Prop extends L.LayerLimit G where
  dirichlet : ∃ mark : Hy (V 4 → cyl), ∀ (t : Hy (V 4)) (t₀), ExteriorTag t t₀ →
    Ev (∃ U, L.ref.cast t ∈ U ∧ Wall.Local (M := flat 4) ⟨Lor.ofSlice G, L.ref.Ω, mark⟩ ∞ U)

/-- Incident conclusion, before the curvature upgrade. -/
structure Tracks (smooth : Bool) (k : ℕ) (B G : Hy Rep) (t : Hy (V 4)) : Prop where
  sound : Ev (L.inc.Exact (grade smooth k) G t)
  metric : JetAt P k eps (L.inc.atTag fun q => G q - B q) t
  curvature (h : Ev (0 < depth t)) :
    JetAt P k eps (L.inc.atTag fun q => L.inc.divided G q - L.inc.divided B q) t

/-- Supply at the ledge + agreement with background in an early region. -/
structure Incoming (smooth : Bool) (k : ℕ) (B G : Hy Rep) : Prop where
  tracks (t : Hy (V 4)) (ht : Ev (t ∈ L.ledge)) : L.Tracks smooth k B G t
  early : Ev (∀ t ∈ L.ledge, t 0 ≤ L.a + 8 → G =ᶠ[𝓝 (L.inc.cast t)] B)

/-- Rise output. -/
structure Rising (smooth : Bool) (k : ℕ) (B start G : Hy Rep) : Prop where
  tracks (t : Hy (V 4)) (ht : Ev (t ∈ L.rise)) : L.Tracks smooth k B G t
  bottom : Ev (∀ t ∈ L.rise, t 0 = L.b (depth t) → G =ᶠ[𝓝 (L.inc.cast t)] start)
  early : Ev (∀ t ∈ L.rise, t 0 ≤ L.a + 2 → G =ᶠ[𝓝 (L.inc.cast t)] B)

structure Prepared (smooth : Bool) (k : ℕ) (B G : Hy Rep) : Prop where
  sound : Ev (∀ t ∈ L.sill, L.ref.Exact (grade smooth k) G t)
  shows (t : Hy (V 4)) (t₀) (ht : Near (𝓝 t₀) t) (ht' : Ev (t ∈ L.sill)) :
    L.Shows k G t t₀ L.w.profile
  early : Ev (∀ t ∈ L.sill, t 0 ≤ L.a + 1 → G =ᶠ[𝓝 (L.ref.cast t)] B)

/-- Reflecting output. -/
structure Reflected (smooth : Bool) (k : ℕ) (B start G : Hy Rep) : Prop where
  sound : Ev (∀ t ∈ L.chamber, L.ref.Exact (grade smooth k) G t)
  shows (t : Hy (V 4)) (t₀) (ht : Near (𝓝 t₀) t) (ht' : Ev (t ∈ L.chamber)) :
    L.Shows k G t t₀ L.w.profile
  bottom : Ev (∀ t ∈ L.chamber, L.lateTime t = 0 → L.ref.Same G start t)
  traces : Ev (∀ t ∈ L.chamber, L.ref.Traces G B t)

end Plan

section
variable [Moment]

/-- Source for estimates in the incident boost: either early agreement with
B, or the leg input from the annulus. -/
def Plan.Origin (L : Plan) (n : Nav) (B g G : Rep) (t : V 4) : Prop :=
  (t 0 ≤ L.w.early - 1 ∧ G =ᶠ[𝓝 (L.inc.cast t)] L.inc.boost n B) ∨
  (0.34 ≤ depth t ∧ L.inc.point n t ∈ L.w.strip ∧
   G =ᶠ[𝓝 (L.inc.cast t)] L.inc.boost n g)

end

/-- Reference estimates and navigation. -/
structure Surveyed (L : Plan) (n : Hy Nav) (B : Hy Rep) : Prop where
  tame : Tame n
  inc : L.IncRef (L.inc.boost n B)
  ref : L.LayerRef (L.ref.boost n B)

/-- Maxwell upgrade hypothesis: incident tracking along the axial segment,
with estimates from the leg or from early agreement at the upper endpoint.
Use when the ray entering the guard is at retarded time t. -/
structure Axial (L : Plan) (smooth : Bool) (k : ℕ) (n : Hy Nav)
    (B g G : Hy Rep) (t : Hy (V 4)) (z : Hy ℝ) : Prop where
  through : Ev (z ∈ Icc (zeta * depth t) 0.506)
  origin : Ev (L.Origin n B g G (label (t 0) z (angle t)))
  tracks (x : Hy ℝ) (hx : Ev (x ∈ Icc (zeta * depth t) z)) :
    L.Tracks smooth k (L.inc.boost n B) G (label (t 0) x (angle t))
  zero : Ev (depth t = 0 → G =ᶠ[𝓝 (L.inc.cast (zoom t))] L.inc.boost n B)

/-- The glued passage is ready for wall readout and final propagation of
rays. It contains two regions for this computation:

* X from the seam to ζD;
* Z up to 2D.

Its horizontal time is temporal on the entry. -/
structure Arrived (L : Plan) (smooth : Bool) (k : ℕ) (p : Pol)
    (n : Hy Nav) (g : Hy Rep) (b : Hy (cyl → cyl)) (A : Hy Passage) : Prop where
  good : Ev (A.Good (grade smooth k) p b L.w g)
  factor : Ev (A.W.Ω = Canvas.factor 1)
  mark : Ev (A.W.mark = Canvas.mark 1)
  entry : Ev (A.E = {p ∈ A.K | p 0 = 2 * r0})
  horizontal : Ev (A.W.h.TemporalOn (fun p => p 0) A.E)
  incident (t : Hy (V 4)) (t₀) (ht : Near (𝓝 t₀) t)
      (hd : Ev (depth t ∈ Icc (zeta * L.D) (startX (t 0))))
      (hu : Ev (t 0 ≤ L.high 2 (angle t))) :
    Ev (L.inc.point n t ∈ A.K) ∧
    NearJet k (L.inc.atTag (L.inc.boost n A.W.h.mat)) (fun _ => eta 4) t t₀
  layer (t : Hy (V 4)) (t₀) (ht : Near (𝓝 t₀) t)
      (hd : Ev (depth t ∈ Icc 0 (2 * L.D)))
      (hu : Ev (t 0 ≤ L.high 2 (angle t))) :
    Ev (L.ref.point n t ∈ A.K) ∧
    L.Shows k (L.ref.boost n A.W.h.mat) t t₀ L.w.profile

/-! ## Contracts -/

/-- The chosen navigation. -/
class Navigation [Request] [Design] [Scene] where
  navigate : Hy Rep → Hy Nav

export Navigation (navigate)

/-- Shooting. -/
class PilotAPI [Navigation] : Prop where
  tame {B : Hy Rep} (hB : Ahead B) : Tame (navigate B)
  related {B B' : Hy Rep} (hB : Ahead B) (hB' : Ahead B') (h : Twins B B') :
    Related (navigate B) (navigate B')
  inc {L : Plan} {k : ℕ} (ho : L.Ok k) {B : Hy Rep} (hB : Ahead B) :
    L.IncEstimate (L.inc.boost (navigate B) B)
  layer {L : Plan} {k : ℕ} (ho : L.Ok k) {B : Hy Rep} (hB : Ahead B) :
    L.LayerEstimate (L.ref.boost (navigate B) B)

/-- Division through the wall for the boosted backgrounds. -/
class DivisionAPI : Prop where
  inc {L : Plan} {k : ℕ} (ho : L.Ok k) {G : Hy Rep} (hg : L.IncBase G) :
    L.IncRef G
  layer {L : Plan} {k : ℕ} (ho : L.Ok k) {G : Hy Rep} (hg : L.LayerBase G) :
    L.LayerLimit G

/-- The upgrade via incident curvature transport. -/
class FluxAPI : Prop where
  init {L : Plan} {smooth : Bool} {k j : ℕ} (hk : 30 ≤ k) (hj : 100 * k ≤ j)
      (ho : L.Ok j) {n : Hy Nav} {B g G : Hy Rep} (hB : Ahead B)
      (hn : Surveyed L n B) (hg : LegEnd smooth j L.w B g)
      {t : Hy (V 4)} {t₀} (ht : IncidentTag t t₀)
      (hu : Ev (t 0 ≤ L.high 85 (angle t)))
      (hG : Ev (L.inc.Exact (grade smooth j) G t))
      (horig : Ev (L.Origin n B g G t)) :
    L.Tracks smooth k (L.inc.boost n B) G t

  weave {L : Plan} {smooth : Bool} {k j : ℕ} (hk : 30 ≤ k) (hj : 10000 * k ≤ j)
      (ho : L.Ok j) {n : Hy Nav} {B g G : Hy Rep} (hB : Ahead B)
      (hn : Surveyed L n B) (hg : LegEnd smooth j L.w B g)
      {t : Hy (V 4)} {t₀} (ht : ExteriorTag t t₀)
      (hu : Ev (t 0 ≤ L.high 85 (angle t)))
      (hp : Ev (L.lateTime t ≤ 1))
      {z : Hy ℝ} (h : Axial L smooth (100 * k) n B g G t z) :
    L.Shows k (L.amplify G) t t₀ L.w.profile

/-- Solve beyond the ledge, through a collar of the guard.

Here one propagates a solution whose *only* curvature information
is in the form of bounds vs. the incident reference (with losses),
as opposed to precise scaled asymptotics. The latter are recovered
separately, by `FluxAPI.weave`.

This interface corresponds to the propagation statement at the
beginning of §ADh4 (before Step ADh4.1), with overlaps. The input
already includes the part around the tilted bottom, and early
agreement (see `Incoming`).
-/
class RiseAPI : Prop where
  run {L : Plan} {smooth : Bool} {k : ℕ} (hk : 30 ≤ k) (ho : L.Ok (1000 * k))
      {B start : Hy Rep} (hB : L.IncRef B) (hs : L.Incoming smooth (1000 * k) B start) :
    ∃ G : Hy Rep, L.Rising smooth k B start G

/-- Solve in the reflection layer beyond the guard.

Here both input and output include precise curvature information;
the limiting profile combines the incident and reflected waves
(the latter is off at input). There is no loss needed anymore,
canceling even the size scale of divided Weyl in the curvature comparison.

This interface corresponds to the layer lemma of §ADi2,
before the wall readout and propagation of the last null face.
-/
class ReflectAPI : Prop where
  run {L : Plan} {smooth : Bool} {k : ℕ} (hk : 30 ≤ k) (ho : L.Ok (1000 * k))
      {B start : Hy Rep} (hB : L.LayerRef B) (hs : L.Prepared smooth (1000 * k) B start) :
    ∃ G : Hy Rep, L.Reflected smooth k B start G

/-- Readout (along with `ClockAPI`). -/
class ReadoutAPI [Navigation] [Clocks] : Prop where
  report {L : Plan} {smooth : Bool} {k : ℕ} (hk : 30 ≤ k) (ho : L.Ok (100 * k))
      {p : Pol} {T : Hy ℝ} {b : Hy (cyl → cyl)} {B g : Hy Rep} {A : Hy Passage}
      (hB : Ahead B) (hb : Adjusted T b)
      (hn : Tame (navigate B))
      (ha : Arrived L smooth (100 * k) p (navigate B) g b A)
      (hgood : Ev (A.Good (grade smooth k) p b L.w g)) :
    Report smooth k p b L.w B g A ∧ Rays k p b L.w B A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
