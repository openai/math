module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Canonical
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Template
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Bundle
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Solve
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Post


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField Set Packet ElasticDrive Ride
open scoped FastPack Pointwise

namespace HorizontalSolver

/-!
## Studio: reference particle solutions for the emission stage

One quiet reference for each compact lane (in fact, for every
block and strip, whether its track is compact or not).
On a banked lane we use the same solution as the Engine.
-/

section

export Bank (block)

/-- Which reference area to use. -/
def side : Block → Bank
  | .inner | .core => .core
  | .spin | .cap | .reserve | .outer => .spin

theorem banked {b i} (h : AxisymmetricTransport.banked b i) : ∃ j, b = block j ∧ i = .rc := by
  obtain ⟨rfl | rfl, rfl⟩ := AxisymmetricTransport.banked_iff.mp h
  · exact ⟨.core, rfl, rfl⟩
  · exact ⟨.spin, rfl, rfl⟩

theorem sleeping {b i} (c : track b i = .compact) :
    awake b i = false ↔ ¬ AxisymmetricTransport.banked b i := by
  have n : ¬ AxisymmetricTransport.padded b i := by
    intro h
    obtain ⟨rfl | rfl, rfl⟩ := AxisymmetricTransport.padded_iff.mp h <;> cases c
  rw [awake, decide_eq_false_iff_not, or_iff_left n]

theorem compact_lane (j) : track (block j) .rc = .compact := by cases j <;> rfl

variable [Scale] [ElasticDrive.Base] [GratingSpectrum]

/-- Free population to subtract in the report. -/
def free (b : Block) (i : Strip) : Qpkt :=
  if AxisymmetricTransport.banked b i then Base.m (side b) else 0

/-- Grating injection (as in the Engine; free, not corrected for the bed). -/
def dose (b : Block) (i : Strip) (g : Skt) : Qpkt :=
  if b = .core ∧ i = .rc then GratingSpectrum.feed g else 0

omit [GratingSpectrum] in
theorem free_passive {b i} (h : ¬ AxisymmetricTransport.banked b i) : free b i = 0 :=
  ite_eq_right h

omit [ElasticDrive.Base] in
theorem dose_passive {b i} (h : ¬ AxisymmetricTransport.banked b i) (g) : dose b i g = 0 :=
  ite_eq_right (by rintro ⟨rfl, rfl⟩; exact h rfl)

/-- Rest sheet: studio area as a function of position (not speed).
A vertical view of an Engine reference. See `crop` in Loading. -/
def sheet : Block → Ypk
  | .inner => liftY (dipY 0 (Base.Yref .core))
  | .core => Base.Yref .core
  | .spin => Base.Yref .spin
  | .cap | .reserve | .outer => liftY (dipY 1 (Base.Yref .spin))

/-- Like `ElasticDrive.Drive.kit`, also for passive strips. -/
def stage (b : Block) (i : Strip) (g : Skt) (a p : Ypk) : Kit Qpkt :=
  EquippedProof.plane (sheet b) a p (free b i + dose b i g)

variable [Vacuum] [Reference]

export Template (staticY staticP tolerance)

def basis (b : Block) (i : Strip) :=
  stage b i origin.gr (staticY b) (staticP b)

variable [Solver]

/-- Base point for the Wake solver. A genuine solution from the
unmasked narrow solver, not a stationary solution. -/
def studio (b : Block) (i : Strip) : Wake.Reference :=
  ⟨basis b i, Ride.solve false (basis b i)⟩

theorem studio_eq (j) : studio (block j) .rc = wakeRef j := by cases j <;> rfl

end

/-!
## Comparing actual and ideal lanes

Between actual (Release) and ideal (Engine) lanes we interpolate analytically:
the quiet fields differ, even the form of the radial acceleration. We put both
into one fixed disk ('Dial') where the Wake solver applies. Only need worlds
one at a time here; we use the Duo construction also for the comparisons.

We turn on the close-to-origin Engine data, to reach the ideal lane.
We then turn knobs for bed geometry, curtain scratch, etc., to reach the
actual lane. This second step has a large radius.
-/

variable [Scale]

/-- Bed knob, passive amplification knob, amendments. -/
abbrev Knob := (𝓡 × 𝓡) × Scratch

/-- Engine offsets (grating, curtain dY, pressure) and knobs. -/
abbrev Dial := Drive × Knob

end HorizontalSolver

variable [Scale]

namespace FastPack
fast_stage HorizontalSolver.Knob
fast_stage HorizontalSolver.Dial
end FastPack

namespace HorizontalSolver

abbrev span : ℝ := Real.exp (0.30 * Ex.P)
abbrev entry : 𝓡 := cpowN (-0.30 * Ex.P)
abbrev magnify : ℝ := Real.exp 2.5e33

abbrev padSize : 𝓡 := cpowN 2e32

namespace Dial

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}

abbrev Close (w : Width) (f : Packet b) :=
  Packet.Good w f ∧ WOver f tWeight univ (.const tolerance)
end

/-- Permits the move from studio to Engine (increments of not only the
area and pressure curtains but also the grating itself). -/
structure Ready (w : Width) (d : Drive) : Prop where
  shape : Grating w d.gr
  gr : Close w d.gr
  dY : Close w d.dY
  p : Close w d.p

/-- Scratch fields afforded on a dial: a uniform enlargement of the
usual compact scratch box. -/
abbrev tape (w : Width) : Set Scratch :=
  padSize • {s | Scratch.Good w .compact s}

abbrev Limits (w) (j : Knob) :=
  (‖j.1.1‖ ≤ span ∧ ‖j.1.2‖ ≤ magnify) ∧ j.2 ∈ tape w

variable (d : Dial)
abbrev bed := d.2.1.1
abbrev gas := d.2.1.2
abbrev marks := d.2.2

abbrev box (w : Width) : Set Dial := {d | Ready w d} ×ˢ {j | Limits w j}

end Dial

section
variable [AxisymmetricTransport] [Vacuum] [Reference]

def offsets (b : Block) (s : Scene) : Drive :=
  (s.gr - origin.gr, s.dY b - staticY b, s.dp b - staticP b)

variable [Challenge]

def actual (b : Block) (p : Post) : Duo Dial :=
  fun w => (offsets b (p.scene w), (1, 1), p.scratch w)

def ideal (b : Block) (p : Post) : Duo Dial :=
  fun w => (offsets b (p.scene w), 0)
end

/-!
## Loading: analytic comparison family

Deform one horizontal solver between studio, Engine, and actual lanes.
The passive knob `gas` scales the density of a thin lane by huge factors,
as well as the continuity amendment. The `bed` knob tunes quiet-bed
corrections. In particular the grating is compiled either with or without
bed correction at the *same* dial drive; the interpolation therefore has
a quadratic term.
-/

section

namespace Dial
variable (d : Dial) (b : Block) (i : Strip)

/-- Area and pressure amendments, including direct forces. -/
def dy := playQ (liftQ d.1.dY) + d.marks.Y
def z := -playQ (gz (liftQ d.1.p)) + (d.marks.fz - TrigonometricField.dz d.marks.p)
def a := -playQ (da (liftQ d.1.p)) + (d.marks.fa - PhysQ.da d.marks.p)

variable [AxisymmetricTransport] [ElasticDrive.Base]

def drift := d.bed • playQ (AxisymmetricTransport.u b i - Compact.speed)

/-- Very cheap compared to the adjustment `height` to the Kit's Z₀-field. -/
def warp := d.bed • playQ (AxisymmetricTransport.Y b i - liftQ (sheet b))
def height := d.bed • playQ (AxisymmetricTransport.Y b i)
def density :=
  (if AxisymmetricTransport.banked b i then d.bed else d.gas) • playQ
    (AxisymmetricTransport.m b i - free b i)

variable [GratingSpectrum] [Vacuum] [Reference] [Birth]

def data := origin.gr + d.1.gr

def birthCorrection : Qpkt :=
  if b = .core ∧ i = .rc then born d.data - GratingSpectrum.feed d.data else 0

def doseCorrection : Qpkt :=
  dose b i d.1.gr + d.bed • d.birthCorrection b i

/-- Whole grating injection; will become the term that **isn't**
subtracted on billing. -/
def fresh : PhysQ := playQ (dose b i origin.gr + d.doseCorrection b i)

def adjustment : Kit PhysQ :=
  ((d.drift b i, 0, d.density b i + playQ (d.doseCorrection b i)),
   (d.warp b i, d.height b i, d.dy),
   (d.z, d.a, d.gas • d.marks.fm))

/-- Data to feed to the Wake solver. -/
def load : Kit PhysQ :=
  Kit.play (basis b i) + d.adjustment b i

omit [AxisymmetricTransport] [ElasticDrive.Base] [Vacuum] in
theorem fresh_eq : d.fresh b i =
    playQ (dose b i d.data + d.bed • d.birthCorrection b i) := by
  have h : dose b i d.data = dose b i origin.gr + dose b i d.1.gr := by
    unfold dose; split
    · exact feed.map_add ..
    · exact (add_zero _).symm
  rw [fresh, doseCorrection, h, add_assoc]

theorem load_m : (d.load b i).m₀ = (playQ (free b i) + d.density b i) + d.fresh b i := by
  change playQ (free b i + dose b i origin.gr) + (d.density b i + _) = _
  rw [fresh, playQ.map_add, playQ.map_add, add_add_add_comm]

theorem load_fm : (d.load b i).fm = d.gas • d.marks.fm := by
  change playQ 0 + d.gas • d.marks.fm = _
  rw [playQ.map_zero, zero_add]

end Dial

variable [Challenge] [AxisymmetricTransport] [ElasticDrive.Base]

open Wake

variable [GratingSpectrum] [Vacuum] [ElasticDrive.Reference] [Birth] [Solver]

abbrev freshCost : ℝ := Real.exp 10

/-- Admissibility, proved in Loading. The injection price takes advantage
of support to afford the velocity factor on billing. -/
class Loading : Prop where
  canonical (b i) : (studio b i).Canonical
  near {w d b i} : d ∈ Dial.box w → track b i = .compact →
    Near w (studio b i) (d.load b i)
  fresh {w d b i} : d ∈ Dial.box w →
    TrainScale w (d.fresh b i) pWeight (fun x => freshCost / Wake.range (Frame.z x))

end

/-!
## Single-world solution and billing

This interface is shared between:
* solving uniformly on dials,
* identifying the equations at special dials,
* solving and matching at actual release and Engine settings.

In the standalone (narrow) version, a comparison run in extreme exterior
can have large velocity. So even flux is not inexpensive to bill. But the
**subtracted** billing works: the horizontal solver controls the flux
difference (`flux`, using *no mass amendments*); and injections vanish
where velocity is large (built into `fresh` price).

We work with the full (not angular mean) subtracted flux. For all three
fields, the difference on which we report is actually estimated even in
the *particle* cost, which gives ample savings on moment readout.
-/

section

/-- Data, solution and fresh injection. -/
structure Rider where
  x : Kit PhysQ
  y : Run PhysQ
  I : PhysQ

namespace Rider
variable (r : Rider)

/-- Uses initial velocity, but mass before injection. -/
def old : Motion :=
  ((r.x.u₀, r.x.v₀), 0, r.x.m₀ - r.I)

def now : Motion := Wake.motion r.x r.y

def gold := -(r.old.m * r.x.rr₀)
def gnow := -(r.now.m * r.x.rr r.y)

/-- Net changes. -/
def n := r.now.m - r.old.m
def j := r.now.j - r.old.j
def g := r.gnow - r.gold

open PhysQ (sumQ) in
def bill : Mom := (sumQ r.n, sumQ r.j, red (sumQ r.g))

open Wake
variable [Challenge]

/-- Solving and billing. Includes the same estimates whatever the settings,
once the input Kit and injection have been computed. -/
structure Visit (w : Width) (s : Wake.Reference) : Prop
    extends Success w s r.x r.y where
  near : Near w s r.x
  u : Bound w laneRadius r.now.u
  v : Bound w laneRadius r.now.v
  m : Bound w 1 r.now.m
  real : Kit.Rel Conj Conj r.x r.x → star r.now = r.now
  n : Bound w freshCost r.n
  j : Bound w freshCost r.j
  g : Bound w freshCost r.g

theorem Visit.carried {w s} {r : Rider} (h : r.Visit w s) : Carried w s r.now :=
  h.toSuccess.carried h.near

end Rider

variable [Challenge] [ElasticDrive.Base] [AxisymmetricTransport]
  [Vacuum] [GratingSpectrum] [Reference] [Birth]
    [Solver] [Wake.Factory]

def horse (b : Block) (i : Strip) (d : Dial) : Rider :=
  ⟨d.load b i, Wake.run (studio b i) (d.load b i), d.fresh b i⟩

open Dial in
/-- Solving on the entire dial disk; analytic dependence, thinness,
and projection of *paired* release inputs. -/
class Dispatch [SceneRule] : Prop where
  disk (w) : IsDisk (box w)
  settings {b i p} (c : track b i = .compact) (hp : p ∈ Post.box b i) :
    ideal b p ∈ duoSet box ∧ entry⁻¹ • (actual b p - ideal b p) ∈ duoSet box
  project (b i w) : RigOn (fun p => actual b p w) (Post.box b i)
  visit {b i} (c : track b i = .compact) (w : World) {d} (h : d ∈ Dial.box w.width) :
    (horse b i d).Visit w.width (studio b i)
  rig {b i} (c : track b i = .compact) (w : World) :
    RigOn (fun d => (horse b i d).now) (Dial.box w.width)
  reports {b i} (c : track b i = .compact) (w : World) :
    RigOn (fun d => (horse b i d).bill) (Dial.box w.width)
  thin {b i} (c : track b i = .compact) (w : World) {d} (h : d ∈ Dial.box w.width)
    (off : ¬ AxisymmetricTransport.banked b i) (one : d.gas = 1) :
    Wake.Bound w.width thinRadius (horse b i d).now.m

/-- The actual solution uses this rider. -/
def placed (b : Block) (i : Strip) (p : Post) (w : World) :=
  horse b i (actual b p w)

/-- Algorithm used in the compact solver for the Release. -/
def solve (b : Block) (i : Strip) (p : Post) : Duo Motion :=
  fun w => (placed b i p w).now

/-- The Release solver uses this algorithm for compact lanes. -/
class Formula [Spool] : Prop where
  eqn (b i) : track b i = .compact → Spool.solve b i = solve b i

end

end HorizontalSolver
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
