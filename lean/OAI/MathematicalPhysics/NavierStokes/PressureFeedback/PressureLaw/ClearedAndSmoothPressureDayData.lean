module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.LocalPressureToolbox
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Cleared and smooth pressure-day data

The input interface for compiling the pressure law:

* Workspace, rates (`Venue`).
* Geometry price, movement and support hypotheses for a pair of days,
  before and after clearance (`Matchup`).
* Incident fields, input signals and output-test protocol
  (`Contest`, `Team`, `Match`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-! ## Venue and rates -/

theorem fixed_unit (i : Station) : ‖fixed i‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j
    · exact norm_one.le
    · exact IsUltrametricDist.norm_natCast_le_one _ _
    · exact norm_zero.trans_le zero_le_one
  · exact norm_one.ge.trans (norm_le_pi_norm (fixed i) 0)

section

/-- Workspace and support belts (same for both geometries). -/
structure Venue where
  b : Board
  /-- Inner: vorticity support, smooth deliveries. -/
  R : Set AsymptoticVector3
  /-- Law support. -/
  Q : Set AsymptoticVector3
  /-- Admissible (cleared) state support. -/
  W : Set AsymptoticVector3
  /-- Active margins: stronger vertical regularity. -/
  active : Set AsymptoticVector3

structure View where
  g : Vie
  dir : Station → AsymptoticVector3 → AsymptoticVector3

def smoothView (g : Vie) : View := ⟨g, fun i _ => fixed i⟩

/-- Clear view and vertical slice profiles. -/
structure Cut where
  v : View
  χ : AsymptoticVector3 → 𝓡
  mask : Station → AsymptoticVector3 → 𝓡

variable [p : Params]

def ball (rate : ℝ) : Set AsymptoticVector3 := {x | ‖x‖ ≤ rate⁻¹}

def hor (rate : ℝ) : Set AsymptoticVector3 := {x | Horizontal x ∧ ‖x‖ ≤ rate⁻¹}

abbrev width := hor (cost 549)
abbrev bandwidth := Real.exp (p.B 800 * 0.997)
abbrev thin := hor bandwidth

structure Venue.OK (v : Venue) : Prop where
  board : v.b.OK
  wide : wide ⊆ v.b.U
  inner : KSet v.R
  law : KSet v.Q
  outer : KSet v.W
  core : v.R ⊆ v.Q
  cover : v.Q ⊆ v.W
  workspace : v.W ⊆ v.b.Ω
  bound : ∀ x ∈ v.b.Ω, ‖x‖ ≤ cost 540
  thick : ∀ x ∈ v.b.Ω, ∀ d ∈ width, x + d ∈ v.b.Ω

/-- Baseline state estimate. -/
abbrev plain (k : ℕ) : Drum := Drum.space span ∅ width k

/-- Also prices higher orders at a more expensive rate. -/
abbrev body (k : ℕ) : Drum := Drum.space span thin width k

/-! ## Design rates

We use three regimes of temporal derivatives:

* low (through handoff);
* medium (through the last decision and delivery guards);
* higher (through the actuator taper).

All directions and estimates are in labels. In the cleared design,
vertical derivatives additionally have an expensive rate; we ask
vertical estimates of the profiles only on active margins. -/

def pace (lo : 𝓡) (med hi : ℝ) (t : 𝓡) : Set 𝓡 :=
  {x | (t ≤ lo ∧ ‖x‖ ≤ ‖margin‖) ∨
       (t ≤ finish - gap 611 ∧ ‖x‖ ≤ med⁻¹) ∨
       (t ≤ finish - gap 681 ∧ ‖x‖ ≤ hi⁻¹)}

abbrev geometryPace := pace (hand 32) (cost 615) (cost 685)
abbrev graphPace := pace (hand 14) (cost 674) (cost 686)
abbrev finalPace := pace (hand 14) (cost 697) (cost 697)

/-- Smooth design with spatial rate r. -/
abbrev design (r : ℝ) (time : 𝓡 → Set 𝓡) : Drum :=
  Drum.temp wide time (ball r) ∅ 0

/-- Cleared design with horizontal rate r, vertical rate z on active margins. -/
def Venue.pose (v : Venue) (r z : ℝ) (time : 𝓡 → Set 𝓡) : Drum where
  span := wide
  pace := time
  thin x := {d | d ∈ hor r ∨ x ∈ v.active ∧ d ∈ ball z}
  thick := ∅
  grade := 0

/-- Geometry price for transfer errors; requires a small power
of κ. -/
abbrev fine := Real.exp (p.B 800 * (-0.00000001))

end

/-! ## Movement hypotheses -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Simultaneously shift two inputs; measure jets of the relative displacement. -/
def ShiftPair (Y : X → AsymptoticVector3) (p q : X) (dirs : Set X) (A : ℝ) : Prop :=
  JetBound dirs (fun h => Y (p + h) - Y (q + h)) 0 A

end

/-- Spatial movement condition. -/
def Steady (Ω dirs : Set AsymptoticVector3) (Y : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ShiftPair Y x y dirs ‖Y x - Y y‖

/-- Comparison hypothesis, allowing an absolute error at the small scale r. -/
def StepTogether (Ω dirs : Set AsymptoticVector3)
    (Y Z : AsymptoticVector3 → AsymptoticVector3) (r err : ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ShiftPair (Z - Y) x y dirs (err * (‖Y x - Y y‖ ⊔ r))

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Parameter version; shift both labels and parameters. -/
def Movement (Ω : Set AsymptoticVector3) (test : Set X)
    (dir : X → Set (X × AsymptoticVector3)) (Y : X × AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ t ∈ test, ∀ x ∈ Ω, ∀ y ∈ Ω, ShiftPair Y (t, x) (t, y) (dir t) ‖Y (t, x) - Y (t, y)‖

end

/-- Spacetime directions. -/
def shifts (space : Set AsymptoticVector3) (time : 𝓡 → Set 𝓡) (t : 𝓡) : Set Event :=
  ({0} ×ˢ space) ∪ (time t ×ˢ {0})

/-- An oscillatory mask, with primitive. On open charts both have
zero derivative in horizontal directions. -/
structure Wisp (Ω : Set AsymptoticVector3) (m : AsymptoticVector3 → 𝓡) (r : ℝ) : Prop where
  reg : RegularOn m Ω
  nonneg : 0 ≤ r
  primitive : ∃ f : AsymptoticVector3 → 𝓡, RegularOn f Ω ∧
    (∀ x ∈ Ω, ‖f x‖ ≤ r) ∧
    (∀ x ∈ Ω, ∀ v : AsymptoticVector3, dirDerivWithin univ v f x = m x * v 2)

/-! ## Smooth and cleared geometry -/

section

/-- Relative jet of a deformation. -/
def Relative (b : Box Event) (F : FieldOn AsymptoticMatrix3) : Prop :=
  ∀ x ∈ b.U, x ∈ b.test →
    JetBound (b.thin x) (fun y => F y * (F x)⁻¹) x 1

/-- Regularity-grade geometry table (used at grade zero). -/
structure Vie.Rate (g : Vie) (b : Box Event) (P : ℝ) : Prop where
  Y : Tab b g.Y P
  F : Tab b g.F P
  A : Tab b g.A P
  density : Tab b g.density P
  inverse : Tab b g.density⁻¹ P
  L : Tab b g.L P
  relative : Relative b g.F

/-- Closeness in horizontal geometry. -/
structure Vie.Companion (g : Vie) (b : Box Event) (h : Vie) (δ : ℝ) : Prop where
  Y : Tab b (h.Y - g.Y) δ
  density : Tab b (h.density - g.density) δ
  inverse : Tab b (h.density⁻¹ - g.density⁻¹) δ
  L : Tab b (h.L - g.L) δ

variable [p : Params]

abbrev sunny := design (cost 545) geometryPace
abbrev cloudy (v : Venue) := v.pose (cost 545) (cost 800.2) geometryPace
abbrev comparison := Drum.space wide width ∅ 0

/-- Early low-rate exponent (possibly charged by handoff data). -/
abbrev startup := Real.exp (p.S 208.08)

abbrev dawn := Drum.space (Icc (hand (-12)) (hand 32)) (ball (cost 545)) ∅ 0

/-- A smooth pressure day: geometry regularity at the indicated
design rates, vorticity supported on the inner belt. -/
structure Day (v : Venue) (g : Vie) : Prop where
  venue : v.OK
  vie : g.OK v.b
  support : v.b.Holds v.R g.B
  rate : g.Rate (sunny.box v.b) (cost 545)
  dawn_A : Tab (dawn.box v.b) g.A startup
  move : Movement v.b.Ω wide (shifts (ball (cost 545)) geometryPace) g.Y

/-- Oscillatory slice. -/
structure Layer (v : Venue) (m : AsymptoticVector3 → 𝓡) : Prop where
  bill : Tab ((cloudy v).spatial v.b.Ω) m (cost 545)
  wisp : Wisp v.b.Ω (m - 1) (fine * bandwidth⁻¹)

/-- A cleared pressure day: typically no longer smooth in the vertical
direction at moderate resolution, also carrying layer profiles.
Station directions now close to fixed instead of fixed. -/
structure ClearDay (v : Venue) (c : Cut) : Prop where
  venue : v.OK
  vie : c.v.g.OK v.b
  support : v.b.Holds v.W c.v.g.B
  rate : c.v.g.Rate ((cloudy v).box v.b) (cost 545)
  move : Movement v.b.Ω wide (shifts (hor (cost 545)) geometryPace) c.v.g.Y
  dir : ∀ i,
    Tab ((cloudy v).spatial v.b.Ω) (fun x => c.v.dir i x - fixed i) fine
  horizontal : ∀ i, ∀ x ∈ v.b.Ω, Horizontal (c.v.dir i x)
  layer : Layer v c.χ
  mask : ∀ i, Layer v (c.mask i)

/-- Pair of days with horizontal geometry close; after clearance
the vorticity carries a layered factor χ (up to small errors). -/
structure Matchup (v : Venue) (g : Vie) (c : Cut) : Prop where
  day : Day v g
  clear : ClearDay v c
  companion : g.Companion (comparison.box v.b) c.v.g fine
  pin : Tab (comparison.box v.b) (fun x => c.v.g.B x - c.χ x.2 • g.B x) fine
  step : ∀ t ∈ wide, StepTogether v.b.Ω width
    (slice g.Y t) (slice c.v.g.Y t) bandwidth⁻¹ fine

end

/-! ## Contest protocol -/

/-- Test a single output functional in addition to the coarse state
estimate. Probe includes any volume density. -/
structure Contest (ι : Type) where
  size : ℝ
  signal : ι → 𝓡
  instant : 𝓡
  target : 𝓡
  tol : ℝ

/-- Fields in the current geometry. -/
structure Team where
  /-- Incident velocity. -/
  Q : FieldOn AsymptoticVector3
  probe : AsymptoticVector3 → AsymptoticVector3

variable {ι : Type}

/-- Probe applied to an output slice. -/
def Spool.test (v : Venue) (s : Team) (f : AsymptoticVector3 → AsymptoticVector3) : 𝓡 :=
  spaceIntegral (v.b.Ω.indicator fun x => s.probe x ⬝ᵥ f x)

def Contest.score (c : Contest ι) (v : Venue) (r : Team) (m : FieldOn AsymptoticVector3) : 𝓡 :=
  Spool.test v r (slice m c.instant)

def Contest.Win (c : Contest ι) (v : Venue) (r : Team)
    (m : FieldOn AsymptoticVector3) (extra : ℝ) : Prop :=
  ‖c.score v r m - c.target‖ ≤ c.tol ⊔ extra

variable [p : Params]

structure Contest.OK [Index ι] (c : Contest ι) : Prop where
  nonneg : 0 ≤ c.size
  varies : Varies c.signal
  signal : ∀ i, ‖c.signal i‖ ≤ cost 675 * c.size
  instant : c.instant ∈ span
  tol : (cost 598)⁻¹ * c.size ≤ c.tol
  active : Active c.instant → peak 0.60 * c.size ≤ c.tol

/-- Protocol for the pair of teams, smooth then cleared, needed
in slicing and compilation. (It's enough here to pay peak height
everywhere except on active tags.) Smooth stability will be supplied
per contest; no disturbance closure hypothesis. -/
structure Contest.Match (c : Contest ι) (v : Venue) (s r : Team) : Prop where
  probe : Tab (Box.jet v.b.Ω (ball (cost 548))) s.probe (cost 548)
  incident : Tab ((Drum.space span (ball (cost 548)) ∅ 0).box v.b) s.Q (peak 1 * c.size)
  probe_close : Tab (Box.jet v.b.Ω width) (r.probe - s.probe) fine
  incident_close : Tab ((Drum.space span width ∅ 0).box v.b) (r.Q - s.Q) (fine * c.size)
  clear_tag : ∀ t ∈ span, Active t →
    Tab (Box.jet v.b.Ω width) (slice r.Q t) (cost 548 * c.size)

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
