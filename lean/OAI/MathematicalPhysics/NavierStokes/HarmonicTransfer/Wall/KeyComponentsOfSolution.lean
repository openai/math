module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageRelease
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet Set
open scoped FastPack

variable [Scale]

namespace Wall

/-! ## Exterior regions and frequently used estimates

Prices use explicit real exponentials (`T` has norm exp(1)).
-/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

/-- Outside a small fraction of bending length. -/
def Mid : Set X := {x | Real.exp (0.25 * Ex.H) < ‖Frame.z x‖}

/-- Much farther still, but only need a fraction of fast speed. -/
def Far : Set X := {x | Real.exp (0.1 * Ex.P) < ‖Frame.z x‖}

end

abbrev hrad (e : ℝ) := Real.exp (e * Ex.H)
abbrev prad (e : ℝ) := Real.exp (e * Ex.P)

section

variable [Challenge]
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}

/-- Shorthand for constant cost duo estimate. -/
abbrev DO (f : Duo (Packet b)) (s : Set X) (k : ℝ) :=
  DWOver f tWeight s (.const k)

/-- Profile with three thresholds. -/
@[mk_iff]
structure Profile (f : Duo (Packet b)) (g m v : ℝ) : Prop where
  fits : Fits f g
  mid : DO f Mid m
  far : DO f Far v

end

/-! ## Normalization of wall pressure -/

/-- Pressure normalization with area `a` (near one half). -/
def normalize (a f : Skt) :=
  a * mean f - (1 / 2 : 𝓡) • am f

/-- For normalization in the Engine inertia identity we use a tapered area.
On the plateau it agrees closely with the reference `MW`. -/
def area [ElasticDrive.Base] : Skt :=
  (1 / 2 : 𝓡) • 1 +
    (intY .core (intQ (ElasticDrive.Base.m .core)) + intY .core (intQ (ElasticDrive.Base.m .spin)))

/-- Bounds on the tapered area multiplier. -/
class AreaLaw [ElasticDrive.Base] [KPop] [DPop] : Prop where
  pale : Pale .narrow area 1
  close : ‖area - (1 / 2 : 𝓡) • 1‖ ≤ Real.exp (-0.1)
  center : WOver (area - MW • 1) tWeight Farᶜ (.const 0)

/-! ## Column inversion -/

section

/-- Predicted mean displacement, given the wall potential unknown. -/
def w0 (x : Skt) := mean (red x)

variable [KPop] [DPop]

/-- Amplitude compensation to get enough precision in the cap bending term. -/
def compensated (x : Skt) :=
  x + MW⁻¹ • (w0 x * pane x)

/-- Cap contribution model (opposite sign to actual pressure contribution). -/
def bend (x : Skt) :=
  (S / (2 * MW)) • red (dz (dz (red x)))

/-- Column equation left side: inertia from inner gap, and normalized
bending term, at fixed reference area. Compare Paper II (A12.4). -/
def column (x : Skt) :=
  dt (dt x) - normalize (MW • 1) (bend x)

variable [Challenge]

/-- Admissibility of wall force trial (normalized pressure; column equation right side). -/
def ForceOK (f : Duo Skt) : Prop :=
  Profile f (hrad 0.02) (hrad (-0.05)) (prad (-0.01))

/-- Specifications for the column unknown `x`. -/
structure Predicted (x : Duo Skt) : Prop where
  size : Fits x (hrad (-0.04))
  m0 : Fits (fun w => w0 (x w)) (hrad (-1.04))
  m1 : Fits (fun w => dz (w0 (x w))) (hrad (-2.04))
  m2 : Fits (fun w => dz (dz (w0 (x w)))) (hrad (-3.04))
  paneDry : WOver (pane (x .dry)) tWeight Set.univ (.const (hrad (-3.97)))
  pane1 : Fits (fun w => dz (pane (x w))) (hrad (-2.04))
  pane2 : Fits (fun w => dz (dz (pane (x w)))) (hrad (-3.97))
  bend : Fits (fun w => Wall.bend (x w)) (hrad 0.03)
  bend_far : DO (fun w => Wall.bend (x w)) Far (prad (-0.05))
  far : DO (fun w => dt (dt (x w))) Far (prad (-0.01))

/-- Specification for column inversion; a small defect is allowed at center. -/
structure Solution (f x : Duo Skt) : Prop extends Predicted x where
  residual : Profile (fun w => f w - column (x w)) (hrad (-2)) 0 0

class Green where
  act : Duo Skt → Duo Skt

/-- Analytic column solver. -/
class GreenLaw [Green] : Prop where
  rig : RigOn Green.act {f | ForceOK f}
  solve : ∀ {f}, ForceOK f → Solution f (Green.act f)

end

/-! ## Trials and casting -/

/-- Wall force; cap moment; bank shims (adjusting Engine rows to actual
moments). The pressure shims use accumulated values (pressure primitive
through the banks up to the level). The axial flux trials only need their
mean. -/
abbrev Trial := Skt × Mom × ElasticDrive.Rows

namespace Trial
abbrev force (t : Trial) := t.1
abbrev cap (t : Trial) := t.2.1
abbrev shim (t : Trial) := t.2.2
end Trial

end Wall

namespace FastPack

fast_stage Wall.Trial

end FastPack

namespace Wall
namespace Trial

variable (t : Trial)

def N := intY .core (t.shim .core).n + intY .core (t.shim .spin).n + intY .cap t.cap.n
def flux := intY .core (t.shim .core).j + intY .core (t.shim .spin).j + intY .cap t.cap.j

def tail : Bank → Ypk
  | .core => liftY (intY .core (t.shim .spin).n + intY .cap t.cap.n) +
      uppY .core (t.shim .core).n
  | .spin => liftY (intY .cap t.cap.n) + uppY .core (t.shim .spin).n

/-- Feed to Engine, accounting for wall motion and trial parts of moments. -/
def feed (Xw ip : Skt) : ElasticDrive.Feed :=
  ((fun b => (liftY (red Xw) - t.tail b, (t.shim b).g)), red Xw - t.N,
    (dt Xw + U • dz Xw) + ContinuationToEmission.current t.N t.flux, ip)

end Trial

section

variable [KPop] [DPop] [Challenge]

@[mk_iff]
structure ShimOK (c : Duo Mom) : Prop where
  n : Fits (fun w => (c w).n) (prad (-0.1))
  j : Fits (fun w => (c w).j) (prad (-0.1))
  g : Profile (fun w => (c w).g) (hrad (-0.001)) (hrad (-0.09)) (prad (-0.02))

@[mk_iff]
structure CapOK (c : Duo Mom) : Prop where
  n : Fits (fun w => (c w).n) (prad (-0.1))
  j : Fits (fun w => (c w).j) (prad (-0.1))
  g : Fits (fun w => (c w).g) (hrad 2)
  far : DO (fun w => (c w).g) Far (prad (-0.02))

/-- Admissible trial box. -/
@[mk_iff]
structure TrialOK (t : Duo Trial) : Prop where
  force : ForceOK (fun w => (t w).force)
  cap : CapOK (fun w => (t w).cap)
  shim (b : Bank) : ShimOK (fun w => (t w).shim b)

/-- Scene exhibits predicted wall motion. -/
structure Pattern (s : Duo Scene) (x : Duo Skt) : Prop extends Predicted x where
  wall : ∀ w, (s w).Xw = compensated (x w)

end

section

variable [Capacity] [Challenge] [KPop] [DPop] [SceneRule] [ElasticDrive.Playbook]

/-- Admissibility of source and trial. -/
def stage := {p : Source | p.Good} ×ˢ {t | TrialOK t}

structure Casting (p : Source) (t : Duo Trial) (s : Duo Scene) : Prop where
  test : SceneRule.test s
  prediction : ∃ x, Pattern s x ∧ Solution (fun w => (t w).force) x
  feed (w) : (s w).engine.feed = (t w).feed (s w).Xw (p.ip w)
  cap (w) : (s w).cap = (t w).cap
  op (w) : (s w).opCorr = p.op w
  request : ∃ q : ElasticDrive.Request, q.OK ∧
    ElasticDrive.run q = (fun w => (s w).engine) ∧ (∀ w, (q w).2 = p.jet w)

/-- At each stage of the release iteration, cast the scene by running column
prediction and Engine. -/
class CastingLaw : Prop where
  play : ∃ cast : Source × Duo Trial → Duo Scene, RigOn cast stage ∧
    ∀ p t, (p, t) ∈ stage → Casting p t (cast (p, t))

end

/-! ## Further estimates on admissible scenes -/

/-- Pressure gap before adding cap pressure. -/
def inner [AxisymmetricTransport] [Vacuum] (s : Scene) : Skt :=
  dipY 1 (s.dp .spin) - s.dop

section

variable [KPop] [DPop] [Challenge]

structure Running (s : Duo Scene) : Prop where
  pattern : ∃ x, Pattern s x
  iY : Fits (fun w => (s w).engine.feed.iY - (s w).doY) (prad (-0.09))
  iF : Fits (fun w => (s w).engine.feed.iF - (s w).doF) (prad (-0.09))
  dY (b : Bank) : Fits (fun w => (s w).engine.feed.dY b - liftY (s w).doY) (prad (-0.09))
  mid (b : Bank) : DO (fun w => (s w).engine.feed.dp b) Mid (hrad (-0.09))
  far (b : Bank) : DO (fun w => (s w).engine.feed.dp b) Far (prad (-0.02))
  cap_n : Fits (fun w => (s w).cap.n) (prad (-0.1))
  cap_g : Fits (fun w => (s w).cap.g) (hrad 2)
  cap_far : DO (fun w => (s w).cap.g) Far (prad (-0.02))

variable [SceneRule]

/-- Wall potential given by (compensated) predicted shape; feed very close to
wall lift (geometry and flux); stringent pressure shim control exterior. -/
class WallLaw : Prop where
  running : ∀ {s}, SceneRule.test s → Running s

variable [AxisymmetricTransport] [Vacuum] [ElasticDrive.Base]

structure Inertia (s : Duo Scene) : Prop where
  mid : ∀ {x}, Pattern s x →
    DO (fun w => normalize area (inner (s w)) - dt (dt (x w))) Mid (hrad (-0.06))
  far : ∀ {x}, Pattern s x →
    DO (fun w => normalize area (inner (s w)) - dt (dt (x w))) Far (prad (-0.012))
  far_dop : DO (fun w => (s w).dop) Far (prad (-0.009))
  far_spin : DO (fun w => (s w).dp .spin) Far (prad (-0.009))

class InertiaLaw : Prop where
  estimate : ∀ {s}, SceneRule.test s → Inertia s

end

/-! ## Estimates on actual moment responses

When saying a lane "returns" a quantity we mean to the indicated tolerance.
-/

section

variable [KPop] [DPop] [Challenge]

/-- Compact strip comparisons (against Engine rows). -/
structure AgreeMom (c e : Duo Mom) : Prop where
  n : Fits (fun w => (c w).n - (e w).n) (prad (-0.2))
  j : Fits (fun w => mean ((c w).j - (e w).j)) (prad (-0.2))
  g : Fits (fun w => (c w).g - (e w).g) (prad (-0.2))

structure Thin (c : Duo Mom) : Prop where
  n : Fits (fun w => (c w).n) (prad (-0.2))
  j : Fits (fun w => mean (c w).j) (prad (-0.2))

/-- Return on the spin padding. -/
structure SpinReturn (s : Duo Scene) (c : Duo Mom) : Prop extends Thin c where
  g : Profile (fun w => priY (c w).g - (s w).engine.elastic)
    (hrad (-0.0015)) (hrad (-0.095)) (prad (-0.025))

/-- Return on the cap padding. -/
structure CapReturn (s : Duo Scene) (c : Duo Mom) : Prop extends Thin c where
  g : ∀ {x}, Pattern s x →
    Profile (fun w => (c w).g + liftY (bend (x w)))
      (hrad 0.015) (hrad (-0.055)) (prad (-0.025))

end

section

variable [Challenge] [AxisymmetricTransport] [Spool] [SceneRule]

/-- Compact lanes return as predicted by Engine. -/
class CompactReturns : Prop where
  core : ∀ p ∈ Post.box .core .rc,
    AgreeMom (Spool.returnMom .core .rc p) (fun w => (p.scene w).engine.rows .core)
  spin : ∀ p ∈ Post.box .spin .rc,
    AgreeMom (Spool.returnMom .spin .rc p) (fun w => (p.scene w).engine.rows .spin)

/-- Fast lane increments are tiny in mass and mean axial flux. -/
class ThinLaw : Prop where
  spin : ∀ p ∈ Post.box .spin .pad, Thin (Spool.returnMom .spin .pad p)
  cap : ∀ p ∈ Post.box .cap .pad, Thin (Spool.returnMom .cap .pad p)

/-- Spin fast lane returns the elasticity (at level of cumulative pressure). -/
class SpinLaw : Prop where
  spin : ∀ p ∈ Post.box .spin .pad,
    SpinReturn p.scene (Spool.returnMom .spin .pad p)

/-- Cap fast lane returns the bending term (with negative sign). -/
class CapLaw [KPop] [DPop] : Prop where
  cap : ∀ p ∈ Post.box .cap .pad,
    CapReturn p.scene (Spool.returnMom .cap .pad p)

end

end HarmonicTransfer.Wall

end

end OAI.MathematicalPhysics.NavierStokes
