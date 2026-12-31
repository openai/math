module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd

/-!
# The objects of augmented evolution

Stage, inputs (`Feed`) and dependent variables (`Run`) are gathered
in a `Play`. Inputs and dependent variables are also the spaces for the
variations (real or complex).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open Source (Config)

variable {E F : Type}

/-- Working level for seeds and linearized flow. -/
def work (c : Config) := c.r + 10
/-- Top working level. -/
def workHi (c : Config) := c.r + 2000
/-- Force regularity for periodic IFT. -/
def forceReg (c : Config) := c.r + 12000
/-- Top level used in regularity improvement. -/
def high (c : Config) := c.r + 8500
/-- Regularity of metric and slots assumed in the periodic theory. -/
def mid (c : Config) := 7 * c.r / 10

/-- Augmented slot space with scalar coefficients; for real scalars
this is definitionally `Source.Slots c`. -/
abbrev Desk (c : Config) (E : Type) := ((Source.Key c → E) × E) × (Source.Tone c → E)

/-- Dependent variables, metric in lab coordinates. -/
abbrev Run (c : Config) (E : Type) := Tensor E × (ℝ → Desk c E)

variable {c : Config}

namespace Desk

def map (f : E → F) (z : Desk c E) : Desk c F := ((f ∘ z.1.1, f z.1.2), f ∘ z.2)

abbrev ofReal : Desk c ℝ → Desk c ℂ := map Complex.ofReal
abbrev re : Desk c ℂ → Desk c ℝ := map Complex.re
abbrev im : Desk c ℂ → Desk c ℝ := map Complex.im

end Desk

namespace Run

abbrev g (x : Run c E) := x.1
abbrev slots (x : Run c E) := x.2

def map (f : E → F) (x : Run c E) : Run c F := (fun y => f ∘ x.g y, Desk.map f ∘ x.slots)

abbrev ofReal : Run c ℝ → Run c ℂ := map Complex.ofReal
abbrev re : Run c ℂ → Run c ℝ := map Complex.re
abbrev im : Run c ℂ → Run c ℝ := map Complex.im

end Run

/-- Feedback law by repetition (usable even on nonperiodic metrics;
the settings will give a time-echo-invariant law). -/
abbrev Stage.law (s : Stage) := s.par.repeated 0 s.L

/-- A play combines stage, inputs and dependent variables.
We don't assume the equations in this data type. -/
structure Play (c : Config) extends Stage where
  feed : Feed ℝ
  path : Run c ℝ

/-- Regularity of variations of inputs. Force has a global extension as part of the data. -/
structure Feed.Reg (h : ℕ) (u : Feed ℝ) : Prop where
  profile : Source.Valid u.profile
  force : ∃ r, CBd h u.force r

/-- Complex variations. -/
def Feed.RegC (h : ℕ) (u : Feed ℂ) : Prop := u.re.Reg h ∧ u.im.Reg h

/-- Conditions on inputs (without periodicity of force). -/
structure Feed.Good (c : Config) (u : Feed ℝ) : Prop extends u.Reg (forceReg c) where
  rates : Source.Good c u.rates
  near : |u.rates.s - (c.r + 1/2 : ℝ)| < 1/10

namespace Play

variable (p : Play c)

abbrev rates := p.feed.rates
abbrev profile := p.feed.profile
abbrev force := p.feed.force
abbrev g : ER.TenF := p.path.g
abbrev tensor := ER.tensor p.g
abbrev slots : ℝ → Source.Slots c := p.path.slots
abbrev frame (t : ℝ) := (p.slots t).1
abbrev pose (t : ℝ) := (p.slots t).pose

/-- Chart, aligned to lab. -/
def phi := Source.chart p.pose

/-- Inverse chart. -/
def psi := Source.unchart p.pose

/-- Lab event on the source ray. -/
def ray (t : ℝ) := p.phi (X.cons t Cyl.focus)

/-- Metric components simply composed with the chart. -/
def G : ER.TenF := p.g ∘ p.phi

/-- Metric pulled back as tensor. -/
def aligned := pullMetric p.phi p.tensor

/-- Lab-coordinate domain. -/
def domain := p.phi '' p.D

/-- Lab-coordinate slab. -/
def lab (I : Set ℝ) := p.phi '' p.slab I

/-- Allowed support of all actuators and sensors before repetition. -/
def inside := interior (p.lab p.block) \ (p.ray '' p.block)

/-- Equality of dependent variables, including linearized, on actual domain. -/
structure Same (I : Set ℝ) (x y : Run c E) : Prop where
  slots : EqOn x.slots y.slots I
  g : EqOn x.g y.g (p.lab I)

/-- Regularity in lab coordinates. -/
structure Reg [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Set ℝ) (k : ℕ) (x : Run c E) : Prop where
  slots : COn k x.slots I
  g : COn k x.g (p.lab I)

def withVars (u : Feed ℝ) (x : Run c ℝ) := {p with feed := u, path := x}

/-- Take the linearization of an operation on plays by testing a line. -/
def lin [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Play c → E) (u : Feed ℝ) (x : Run c ℝ) : E :=
  deriv (fun t : ℝ => f (p.withVars (p.feed + t • u) (p.path + t • x))) 0

/-- Variation of chart. -/
def linPhi (x : Run c ℝ) (y : X 4) := p.lin (fun q => q.phi y) 0 x

/-- Variation of composed components. -/
def linG (x : Run c ℝ) (y : X 4) := p.lin (fun q => q.G y) 0 x

def linPhiC (x : Run c ℂ) (y : X 4) (i : Fin 4) : ℂ :=
  ⟨p.linPhi x.re y i, p.linPhi x.im y i⟩

def linGC (x : Run c ℂ) (y : X 4) (i : ER.IdS) : ℂ :=
  ⟨p.linG x.re y i, p.linG x.im y i⟩

/-- Frozen effective settings, after reading. -/
def frozen := p.law.freeze p.g

/-- Paths on admissible ranges. -/
structure Ok (I : Set ℝ) : Prop where
  pose : ∀ t ∈ I, (p.pose t).Valid
  temporal : ∀ x ∈ p.lab I, Temporal (p.tensor x)

/-- Time periodicity, also on extensions. -/
structure Periodic : Prop where
  slots : Function.Periodic p.slots p.L
  g : Cyl.Periodic p.g p.L
  force : Cyl.Periodic p.force p.L

/-- Conditions on settings, including support criterion. -/
structure Settings : Prop where
  periodic : p.par.Periodic p.L
  base : p.par.RegBase ⊤ (Cyl.tube 1)
  scale : ∀ x ∈ Cyl.tube 1, p.par.ell x = - x 0
  noScale : p.par.scale = []
  channels : ∃ d > 0, p.par.Channels ⊤ p.inside d

end Play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
