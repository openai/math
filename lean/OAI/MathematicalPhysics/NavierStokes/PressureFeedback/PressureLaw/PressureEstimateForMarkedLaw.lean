module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Loop
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Channel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

open Relay

/-- Stage for the a priori estimate. `Loop` specifies a low interval
as well as a working collar for the geometry.
The collar can differ from the one on which a particular response is
regular. The desk uses its own labels, with map `Y` to physical space;
the map `hat` sends pressure labels to corresponding desk labels. -/
structure Stage where
  v : Venue
  g : Vie
  low : Loop
  weight : 𝓡 → ℝ
  desk : Desk
  Y : FieldOn AsymptoticVector3
  hat : AsymptoticVector3 → AsymptoticVector3

namespace Stage

variable (d : Stage)

abbrev Ω := d.v.b.Ω
abbrev b : Board := ⟨d.low.U, d.Ω⟩

abbrev all := d.desk.span
abbrev early := Icc d.desk.start d.low.b
abbrev late := Icc d.low.a d.desk.stop

/-- Pull a desk field onto pressure labels. -/
def pull {X : Type} (f : FieldOn X) : FieldOn X :=
  fun x => f (x.1, d.hat x.2)

def incident (P : Post) : FieldOn AsymptoticVector3 :=
  fun x => P.inc (x.1, d.g.Y x)

variable [p : Params]

abbrev stop := hand (-1)
abbrev slow := Real.exp (-p.S 206)

abbrev high := ball (cost 812.2)
abbrev mixed := thin ∪ high

/-- Desk hats change labels. -/
structure Chart : Prop where
  openW : IsOpen d.desk.W
  reg : RegularOn d.Y (d.low.U ×ˢ d.desk.W)
  unit : ∀ x ∈ d.low.U ×ˢ d.desk.W, (MovingDomain.frame d.Y x).det = 1
  small : ∀ x ∈ d.desk.zone, ‖MovingDomain.frame d.Y x‖ ≤ cost 812.4

  agree : EqOn d.g.Y (d.pull d.Y) d.b.dom
  hat : BijOn d.hat d.Ω d.desk.W
  preimage : d.Ω ∩ (d.hat ⁻¹' d.desk.core) ⊆ d.v.W
  map : RegularOn d.hat d.Ω
  rate : ∀ x ∈ d.Ω, ∀ vs : List AsymptoticVector3, vs ≠ [] → (∀ v ∈ vs, v ∈ mixed) →
    (0, cds univ vs d.hat x) ∈ Relay.dirs 0 Relay.vert

/-- Early setup; also basis of a full stage. -/
structure OK : Prop where
  venue : d.v.OK
  board : d.b.OK
  span : d.all ⊆ d.low.U
  launch : d.desk.start < d.low.a
  wake : d.low.a < hand (-12)
  leave : d.low.b = stop
  curtain : d.low.b ≤ d.desk.stop
  width : d.low.width = slow
  short : ∀ t ∈ d.all, ‖t‖ ≤ 1
  thick : ∀ x ∈ d.Ω, ∀ z ∈ high, x + z ∈ d.Ω

  vie : d.g.OK d.b
  rate : d.g.Rate ((Drum.space d.all high ∅ 0).box d.b) (cost 812.4)
  support : d.b.Holds d.v.W d.g.B
  chart : d.Chart

  weight : ∀ t ∈ d.early, d.weight t ∈ Icc 1 (cost 812.4)
  gain : ∃ c < 1, 0 ≤ c ∧ ∀ t ∈ d.early, ∀ s ∈ Icc d.desk.start t, ∀ x ∈ d.Ω,
    d.weight t * ‖((d.g.F (t, x))⁻¹)ᵀ * (d.g.F (s, x))ᵀ * d.g.B (s, x)‖ ≤ c * d.weight s

/-- Budget, also rate on active labels for estimating the marked stresses. -/
abbrev budget := cost 802.1

def pose (T : Set 𝓡) : Drum :=
  { d.v.pose bandwidth budget (fun _ => ∅) with span := T }

/-- Temporal rate on the low interval, in particular soft. -/
abbrev soft : Drum :=
  Drum.temp d.low.span (fun _ => d.low.step) ∅ ∅ 0

abbrev highLate : Drum := Drum.space d.late mixed ∅ 0

/-- Full stage, with cleared day. -/
structure Whole (r : Cut) : Prop extends OK d where
  end_eq : d.desk.stop = finish
  collar : d.v.b.U ⊆ d.low.U
  closed : IsClosed d.v.active
  clear : ClearDay d.v r
  agrees : EqOn d.g r.v.g (d.b.slab PressureLaw.span)

  late_rate : d.g.Rate (d.highLate.box d.b) (cost 812.4)
  late_move : Movement d.Ω d.late (shifts mixed (fun _ => ∅)) d.g.Y
  pose : d.g.Rate ((d.pose d.late).box d.b) budget
  soft : d.g.Rate (d.soft.box d.b) budget
  soft_move : Movement d.Ω d.low.span (shifts ∅ (fun _ => d.low.step)) d.g.Y
  cheap : ∀ x ∈ d.b.slab d.low.span, ‖d.g.A x‖ ≤ Real.exp (p.S 207)

end Stage

/-! ## The marked law -/

section

/-- Components of the marked law. Sensors may include weights. -/
structure Film (ι σ : Type) where
  sensor : ι → FieldOn AsymptoticMatrix3
  actor : ι → FieldOn AsymptoticMatrix3
  pin : ι → σ → AsymptoticVector3 → 𝓡
  mark : ι → AsymptoticVector3 → 𝓡

namespace Film
variable {ι σ : Type} (F : Film ι σ)

def read (d : Stage) (M : FieldOn AsymptoticMatrix3) (i : ι) : AsymptoticVector3 → 𝓡 :=
  interval d.desk.start d.desk.stop (fun x => contract (F.sensor i x) (M x))

def input [Index σ] (signal : σ → 𝓡) (i : ι) (x : AsymptoticVector3) : 𝓡 :=
  total fun k => F.pin i k x * signal k

variable [Index ι] [Index σ]

def stress (d : Stage) (signal : σ → 𝓡)
    (M : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticMatrix3 :=
  total fun i =>
    (F.mark i p.2 * (F.read d M i p.2 + F.input signal i p.2)) • F.actor i p

/-- Stress law for the Desk. -/
def law (d : Stage) (signal : σ → 𝓡) : StressLaw :=
  fun M S => EqOn (d.pull S) (F.stress d signal (d.pull M)) (d.b.slab d.all)

/-- Test histories to be killed by the *sum* of the branches. -/
structure Test (l : Loop) (M : 𝓡 → AsymptoticMatrix3) : Prop where
  beat : l.Beat M
  trace : ∀ t ∈ l.span, (M t).trace = 0
  left : M l.a = 0
  right : M l.b = 0

variable [Params]
open Stage (budget)

/-- The branch ensemble. Ordering can depend on label; no vertical
derivative estimates on marks. -/
structure OK (d : Stage) : Prop where
  size : ‖Index.size ι‖ ≤ budget
  sensor : Bill ((d.pose d.late).box d.b) F.sensor budget
  actor : Bill ((d.pose d.late).box d.b) F.actor budget
  pin : Bill ((d.pose d.late).spatial d.Ω) (Function.uncurry F.pin) budget
  early : ∀ i, ∀ x ∈ d.b.slab d.all, ‖F.sensor i x‖ ≤ cost 812.5

  holds : ∀ i, d.b.Holds (d.v.W ∩ d.v.active) (F.actor i)
  vacuum : ∀ i, ∀ x ∈ d.b.slab d.all, F.actor i x ≠ 0 →
    ∀ s ∈ d.all, d.g.B (s, x.2) = 0
  order : ∀ i, ∀ x ∈ d.b.slab d.all, F.actor i x ≠ 0 →
    d.low.b < x.1 ∧ ∀ s ∈ d.all, F.sensor i (s, x.2) ≠ 0 → s < x.1

  mark : Bill (Box.jet d.Ω thin) F.mark budget
  apart : ∀ i j, ∀ x ∈ d.Ω, F.mark i x ≠ 0 → F.mark j x ≠ 0 → i = j
  wisp : ∀ i, Wisp d.Ω (F.mark i - 1) (cost 803.8)⁻¹

  kill : ∀ M, Test d.low M → ∀ x ∈ d.Ω, ∀ t ∈ span,
    (total fun i =>
      intervalIntegral d.low.a d.low.b
        (fun s => contract (F.sensor i (s, x)) (M s)) • F.actor i (t, x)) = 0

end Film

variable [Params] {ι κ σ : Type}

namespace Panel
variable (P : Panel κ σ)

/-- Panel sensing coefficient extended to a full test history. -/
def microphone (r : Cut) (j : κ) : FieldOn AsymptoticMatrix3 :=
  r.v.g.L.extend finish (P.dir r j) (P.sensor j)

/-- Unreduced and station masked. -/
def speaker (r : Cut) (j : κ) (p : Event) : AsymptoticMatrix3 :=
  r.mask (P.station j) p.2 • r.v.g.L.extend start (P.dir r j) (P.actor j) p

end Panel

variable [Index ι] [Index κ]

/-- Exact target kernel after the start time. It is enough to compare
the kernels *unmarked*; the estimate will remove marks from the
reduced observation dynamics. -/
structure Film.Sync (F : Film ι σ) (d : Stage) (P : Panel κ σ) (r : Cut) : Prop where
  kernel : ∀ x ∈ d.Ω, ∀ t ∈ span, ∀ s ∈ span, ∀ Z,
    (total fun i => contract (F.actor i (t, x)) Z • F.sensor i (s, x)) =
      total fun j => contract (P.speaker r j (t, x)) Z • P.microphone r j (s, x)
  signal : ∀ x ∈ d.Ω, ∀ t ∈ span, ∀ k,
    (total fun i => F.pin i k x • F.actor i (t, x)) =
      total fun j => P.pin j k x • P.speaker r j (t, x)

end

/-! ## Tasks -/

namespace Stage
variable (d : Stage)

/-- Incident physically harmonic. -/
def Compatible (p : Post) : Prop :=
  ∀ (x : Event), x ∈ d.b.slab d.all →
    cdiv univ (slice p.inc x.1) (d.g.Y x) = 0 ∧
    ccurl univ (slice p.inc x.1) (d.g.Y x) = 0

/-- Small defect. -/
def Pays (u : Root) (e : ℝ) : Prop :=
  0 ≤ e ∧ d.desk.Le (u.error d.desk d.Y) e

variable [Params]
variable {ι κ σ : Type} [Index ι] [Index κ] [Index σ]

abbrev fee := cost 812.9

/-- A full stage, with a cleared panel and marked law bookable against it. -/
structure Hosting (r : Cut) (P : Panel κ σ) (F : Film ι σ) : Prop where
  whole : d.Whole r
  panel : P.OK d.v r
  film : F.OK d
  sync : F.Sync d P r

/-- The particular well-served contest to which we apply the pressure estimate. -/
structure Case (r : Cut) (P : Panel κ σ) (c : Contest σ) (s : Team) : Prop where
  ok : c.OK
  stable : P.Stable d.v r c s
  incident : Tab ((d.pose span).box d.v.b) s.Q (budget * c.size)
  probe : Tab ((d.pose span).spatial d.Ω) s.probe budget
  reporter : (d.g.shot c.instant).Reports d.Ω s.probe

/-- Incident for an award. -/
structure Near (p : Post) (s : Team) (e : ℝ) : Prop where
  pre : ∀ x ∈ d.b.slab d.all, x.1 ≤ start → ‖d.incident p x‖ ≤ e
  now : ∀ x ∈ d.b.slab span, ‖d.incident p x - s.Q x‖ ≤ e

/-- A cancelling input for the spray test. -/
structure Spray (Q : FieldOn AsymptoticVector3) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  band : ∃ M, Tab (d.highLate.box d.b) Q M
  pose : Tab ((d.pose d.late).box d.b) Q (budget * a)
  shut : ∀ x ∈ d.b.slab d.all, x.1 ∉ d.low.span → Q x = 0
  beat : ∀ x ∈ d.Ω, d.low.Beat fun t => Q (t, x)
  harmonic : ∀ x ∈ d.b.slab d.all, STF (d.g.jac Q x)

  mass : ∃ w : 𝓡 → 𝓡, NearlyInternalOn w d.low.span ∧ (∀ t ∈ d.low.span, 0 ≤ w t) ∧
    (∀ x ∈ d.b.slab d.low.span, ‖Q x‖ ≤ ‖w x.1‖) ∧
    ‖intervalIntegral d.low.a d.low.b w‖ ≤ cost 545 * a

def Before (u : Root) (t : 𝓡) (A : ℝ) : Prop :=
  ∀ x ∈ d.desk.zone, x.1 ≤ t → ‖u.m x‖ ≤ A

/-- Weighted wash conclusion. The estimate is for momentum;
velocity then follows from the incident and projection. -/
def Wash (u : Root) (w : 𝓡 → 𝓡) (e : ℝ) : Prop :=
  ∀ x ∈ d.desk.zone,
    d.weight x.1 * ‖u.m x‖ ≤ ‖intervalIntegral d.desk.start d.desk.stop w‖ ⊔ fee * e

/-- The award: a coarse state estimate, a small early bill, and the win. -/
structure Award (c : Contest σ) (s : Team) (u : Root) (e : ℝ) : Prop where
  coarse : d.desk.Le u.m (fee * (c.size ⊔ e))
  early : d.Before u start (fee * e)
  win : c.Win d.v s (d.pull u.m) (fee * e)

/-- Spray case: a small additional fee is allowed in the output test;
it absorbs the late marked reaction's small-scale leakage. -/
structure Rinse (c : Contest σ) (s : Team) (u : Root) (a e : ℝ) : Prop where
  coarse : d.desk.Le u.m (fee * (a ⊔ e))
  early : d.Before u d.low.b (cost 547 * a ⊔ fee * e)
  win : c.Win d.v s (d.pull u.m) ((cost 803.1)⁻¹ * a ⊔ fee * e)

end Stage

/-- Slice of a desk response, in pressure coordinates. -/
structure Stage.Photo (d : Stage) (u : Root) (t : 𝓡) : Prop where
  reg : RegularOn (slice (d.pull u.m) t) d.Ω
  inside : Inside d.Ω d.v.W (slice (d.pull u.m) t)
  image : slice d.Y t '' d.desk.W = (d.g.shot t).Y '' d.Ω
  emit : send d.desk.W (slice d.Y t) (slice u.m t) =
    (d.g.shot t).output d.Ω (slice (d.pull u.m) t)
  bound : ∀ M : ℝ, 0 ≤ M → (∀ x ∈ d.desk.W, ‖u.m (t, x)‖ ≤ M) →
    ∀ y, ‖send d.desk.W (slice d.Y t) (slice u.m t) y‖ ≤ M

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
