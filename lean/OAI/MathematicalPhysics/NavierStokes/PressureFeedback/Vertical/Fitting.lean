module

public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.Analysis.AsymptoticField.MovingDomain
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Banner.PermissibleAngularDependencies
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Base
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.SingleAngleApertures


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

abbrev Ang (ι : Type) := ι → 𝓡
abbrev Pt (ι : Type) := 𝓡 × AsymptoticVector3 × Ang ι

/-- Data for the split statement. -/
structure Wind (ι : Type) where
  c : Clock
  anchor : 𝓡
  W : Set AsymptoticVector3
  core : Set AsymptoticVector3
  /-- A pause, initial from the anchor, on which to preserve vanishing. -/
  pause : Set 𝓡
  /-- Allowed to impose invariance to the specified shifts. -/
  gate : Ang ι → Set (AsymptoticVector3 × Ang ι)
  phase : AsymptoticVector3 → Ang ι
  /-- Gram and skew (pulled vorticity) of the deformation. -/
  G : Pt ι → AsymptoticMatrix3
  B : Pt ι → AsymptoticMatrix3

namespace Wind

variable {ι : Type} (w : Wind ι)

def sky : Set (Pt ι) := w.c.dom ×ˢ (w.W ×ˢ univ)

variable [param : Params]

abbrev hLog : ℝ := param.B 435
abbrev aLog : ℝ := 2.55 * param.B 360
abbrev cut : ℝ := param.B 455

def ledger (z : ℝ) : Ledger (AsymptoticVector3 × Ang ι) where
  clock := w.c
  cap _ p := ((fun i => cpowN (if i = 2 then z else hLog) * p.1 i), cpowN aLog • p.2)
  dom := w.sky

def sect (θ : Ang ι) {X : Type} (a : Pt ι → X) (t : 𝓡) (x : AsymptoticVector3) : X :=
  a (t, x, w.phase x + θ)

def lift (f : Pt ι → AsymptoticVector3) (p : Pt ι) : AsymptoticVector3 :=
  intervalIntegral w.anchor p.1 (fun t => f (t, p.2))

variable [Fintype ι] [DecidableEq ι]

/-- Rules for a force, at vertical rate `z` (log valuation) and
price `P` (not logged). -/
structure Pays (z P : ℝ) (a : Pt ι → AsymptoticVector3) : Prop where
  filed : LineExtensionBound (w.ledger z) a P
  cycle : ∀ i, ∀ p ∈ w.sky, a (p + (0, 0, Pi.single i 1)) = a p
  allow : ∀ p ∈ w.sky, ∀ u, p.2 ∈ w.gate u → a (p + (0, 0, u)) = a p
  core : ∀ p ∈ w.sky, p.2.1 ∉ w.core → a p = 0
  quiet : ∀ p ∈ w.sky, p.1 ∈ w.pause → a p = 0

structure Carries (z P : ℝ) (f l a b : Pt ι → AsymptoticVector3) : Prop where
  low : w.Pays cut P l
  velocity : w.Pays z P a
  closed : w.Pays z P b
  div : ∀ θ, ∀ t ∈ w.c.dom, ∀ x ∈ w.W, cdiv univ (w.sect θ a t) x = 0
  curl : ∀ θ, ∀ t ∈ w.c.dom, ∀ x ∈ w.W, ccurl univ (w.sect θ b t) x = 0
  law : ∀ p ∈ w.sky,
    w.G p *ᵥ a p + b p + w.B p *ᵥ w.lift a p = w.lift (f - l) p

/-- The rough correction interface. -/
def Splits : Prop :=
  ∀ ⦃z P : ℝ⦄, cut ≤ z → ∀ ⦃f⦄, w.Pays z P f →
    ∃ l a b, w.Carries z (Real.exp (param.B 364) * P) f l a b

end Wind

/-! ## Slack geometry

Here we set node and slot prices, grouping by the geometry being
tested. No price on sweeping through a frequency encounter is
directly supplied: it will come from the per-slot analysis. -/

open PressureFeedback NonlinearStack PolarPhase DifferentialLayer
open Real (exp)
variable [param : Params]

abbrev Site := AsymptoticVector3 × Ang KP

/-- Leading deformation pairs (gradient and velocity of gradient)
at each node (columns indexed in label coordinates). -/
abbrev Ladder := Node 5 → Pt KP → DifferentialLayer.Defo 𝓡

namespace Ladder

/-- Logarithmic derivative. -/
def strainRate (F : DifferentialLayer.Defo 𝓡) := F.2 * F.1⁻¹

/-- Deformation increment in input coordinates. -/
def jumpMatrix (F F' : DifferentialLayer.Defo 𝓡) := F.1⁻¹ * F'.1 - 1

variable (b : Banner KP 5)

/-- Clock (vs weak probe). -/
def Strong (i : PS) := i ≠ 1 ∧ i ≠ 5

/-- Potentially active slot: some shift isn't forced silent here.
Same as `Banner.Active` in the volleys. -/
def Active (i : PS) (z : Site) :=
  ∃ a : Ang KP, (∀ k, b.slot k ≠ i → a k = 0) ∧ z ∉ b.gate i a

/-- Effective frequency at an aperture. -/
def wave (i : PS) (x : AsymptoticVector3) (m : Ang KP) :=
  ∑ k ∈ b.angles i, m k • b.ell i.castSucc • b.grad k x

/-- Planar rule up to an error. `A` is the label skew coefficient. -/
def aligned (k : AsymptoticVector3) (A : AsymptoticMatrix3) :=
  ∃ v : AsymptoticVector3, v 2 = 0 ∧ v ⬝ᵥ k = 0 ∧
    ∀ i, ‖A *ᵥ asymptoticUnitVec i - v ⨯₃ (asymptoticUnitVec i)‖ ≤ exp (-param.B 360.9)

/-- Character slopes with unit coefficient in the main slot angle.
At a strong slot the effective frequency is close to vertical. -/
structure Brace (i : PS) (z : Site) (m : Ang KP) : Prop where
  main : m (.main i) = 1
  gate : ∀ a, (∀ k, b.slot k ≠ i → a k = 0) → m ⬝ᵥ a = 0 → z ∈ b.gate i a
  vertical : Strong i →
    wave b i z.1 m 2 = 1 ∧ ‖wave b i z.1 m - asymptoticUnitVec 2‖ ≤ exp (-2.99 * param.B 360)

abbrev lateCap := pr 358

/-- Same ledger as we're working on (`Wind.ledger`, z = cut),
specified here in terms of banner and clock alone. -/
def sheet (c : Clock) : Ledger Site where
  clock := c
  dom := c.dom ×ˢ b.S
  cap _ z :=
    ((fun i => cpowN (if i = 2 then Wind.cut else Wind.hLog) * z.1 i),
     cpowN Wind.aLog • z.2)

variable (c : Clock)

/-- Geometric requirements at a node. -/
structure NodeGrade (F : Pt KP → DifferentialLayer.Defo 𝓡) : Prop where
  columns : ∀ p ∈ (sheet b c).dom,
    Geo.Tang (F p).1 1 lateCap ∧ ‖(F p).1‖ ≤ exp (2.1 * param.B 360)
  sector : ∀ p ∈ (sheet b c).dom, ∀ w ∈ c.width p.1, ∃ h < 1,
    Geo.Sector (fun z => (F (p.1 + z * w, p.2)).1) h
  strain : ∀ p ∈ (sheet b c).dom, ∀ w ∈ c.width p.1,
    Fare (fun z => strainRate (F (p.1 + z * w, p.2))) lateCap
  static : ∀ q ∈ b.S, ∀ t ∈ c.dom, ∀ u ∈ c.dom,
    DifferentialLayer.beta (F (t, q)) = DifferentialLayer.beta (F (u, q))
  horizontal : ∀ p ∈ (sheet b c).dom, DifferentialLayer.beta (F p) 0 1 = 0
  relative : ∀ p ∈ (sheet b c).dom, ∀ v, ‖(sheet b c).cap p.1 v‖ < 1 →
    ‖(F (p + (0, v))).1 * (F p).1⁻¹‖ ≤ 1

/-- Geometric requirements on an edge. -/
structure EdgeGrade (i : PS) (F H : Pt KP → DifferentialLayer.Defo 𝓡) : Prop where
  plane : ∀ q ∈ b.S, Active b i q → ∃ m, Brace b i q m ∧
    ∀ t ∈ c.dom, aligned (wave b i q.1 m) (DifferentialLayer.beta (F (t, q)))
  drift : Strong i →
    ∀ p ∈ (sheet b c).dom, ∀ v, ‖(sheet b c).cap p.1 v‖ < 1 →
      ‖jumpMatrix (F (p + (0, v))) (H (p + (0, v))) 2 2 -
        jumpMatrix (F p) (H p) 2 2‖ ≤ exp (-2.8 * param.B 360)
  weak : ¬ Strong i → ∀ p ∈ (sheet b c).dom,
    (∀ w ∈ c.width p.1,
      Fare (fun z => jumpMatrix (F (p.1 + z * w, p.2)) (H (p.1 + z * w, p.2)))
        (exp (-param.B 360.9))) ∧
    ‖DifferentialLayer.beta (F p) - DifferentialLayer.beta (H p)‖ ≤ exp (-param.B 360.9)

/-- Geometric requirements on a slot stack on the late clock.

Stationary B and clearance are requested only on that clock, in
label units. `relative` is a condition for preserving angular and
spatial rates under taking reciprocals, not time prices (see
`sector` for that). `drift` controls spatial rates through the gauge
at an encounter shift. -/
structure Grade (l : Ladder) (b : Banner KP 5) (c : Clock) : Prop where
  det (n) : ∀ p ∈ (sheet b c).dom, (l n p).1.det = 1
  node (n) : NodeGrade b c (l n)
  edge (i) : EdgeGrade b c i (l i.castSucc) (l i.succ)

end Ladder

/-! ## Workspace and kinematics -/

section
variable (b : Banner KP 5)
variable {w : World KP} (f : DifferentialLayer.Frame w.Sym 5)

/-- The absolute leading ladder of an apron frame. -/
def ladder (r : Node 5 → DifferentialLayer.Defo w.Sym) : Ladder :=
  fun n p => w.pathF p.2 (r n) p.1

/-- Frozen deformation identity plus actual kinematics. First three
fields are `Wrapper.Frozen`; restate to keep interfaces independent. -/
structure Steps : Prop where
  pref (n) : DifferentialLayer.DPred ((b.score w 1).stack.pref n) (f.F n)
  velocity (i : PS) : DifferentialLayer.VPred ((b.score w 1).stack.pref i.succ) (f.X i).1
  child (i : PS) :
    ((b.score w 1).cell i).fChild (f.F i.castSucc) (f.X i).1 = f.F i.succ
  speed (n) : ∀ p ∈ w.S,
    dirDerivWithin univ (1, 0) (fun p => (ladder f.F n p).1) p = (ladder f.F n p).2

/-- On some P session this is the ladder. -/
def Mount (l : Ladder) (c : Clock) : Prop :=
  ∃ (w : World KP) (f : DifferentialLayer.Frame w.Sym 5), b.Fits w ∧
    (∀ j, ‖w.dx j‖ ≤ exp (if j = 2 then Wind.cut else Wind.hLog)) ∧
    c.dom ⊆ w.U ∧ Steps b f ∧ ladder f.F = l
end

namespace Wind

variable (b : Banner KP 5) (w : Wind KP)

/-- Workspace and phase. Gates and support workspace are stable
also for small vertical signal-processing windows.
Time is anchored on a short virtual interval; the anchor need not
be its left endpoint. -/
structure Rigged : Prop where
  surface : Surface P.plan b
  stable : b.Stable (pr 443)⁻¹
  gates (u) : w.gate u = ⋃ i, b.gate i u
  phase : w.phase = b.theta
  space : w.W = b.W
  outside : IsOpen (w.W \ w.core)
  thick : ∀ x ∈ w.W \ w.core, Metric.ball x (pr 443)⁻¹ ⊆ w.W \ w.core
  clock : w.c.OK
  ord : w.c.dom.OrdConnected
  anchor : w.anchor ∈ w.c.dom
  pause : ∀ t ∈ w.c.dom ∩ w.pause, uIcc w.anchor t ⊆ w.pause
  short : ∀ t ∈ w.c.dom, ‖t - w.anchor‖ ≤ 1
  span : ∀ t ∈ w.c.dom, w.c.span t ≤ 1

/-- Coefficient regularity. -/
structure Ready : Prop where
  tagG : b.Tag (w.c.dom ×ˢ w.W) w.G
  tagB : b.Tag (w.c.dom ×ˢ w.W) w.B
  G : HasLineExtensionBound (w.ledger (param.B 454.99)) w.G
  B : HasLineExtensionBound (w.ledger (param.B 454.99)) w.B

/-- Leading agreement. No wavelength costs here. -/
def Matches (l : Ladder) : Prop :=
  ∀ p ∈ w.sky, ∀ v ∈ w.c.width p.1,
    Fare (fun z => (w.G - (DifferentialLayer.gram ∘ l 6)) (p.1 + z * v, p.2)) (pr 363)⁻¹ ∧
    Fare (fun z => (w.B - (DifferentialLayer.beta ∘ l 6)) (p.1 + z * v, p.2)) (pr 363)⁻¹

end Wind

/-- The split, under the geometric and analytic hypotheses. -/
class SplitTheory : Prop where
  splits : ∀ [Scale] [p : Params] [Separated p]
    {b : Banner KP 5} {w : Wind KP} {l : Ladder},
    w.Rigged b → w.Ready b → Mount b l w.c → l.Grade b w.c → w.Matches l →
    w.Splits

end PressureFeedback.Vertical

end

end OAI.MathematicalPhysics.NavierStokes
