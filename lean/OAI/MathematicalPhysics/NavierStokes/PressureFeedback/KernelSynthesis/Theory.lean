module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ClearedAndSmoothPressureDayData
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.LocalPressureToolbox
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Basic
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Hearing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Loop


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.KernelSynthesis
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-- One patch of the short-path reference.

`axes` are in the first of two tilted flags: absolute deformation
columns with a label basis; `A` the generator of this deformation.

The collar is a static spatial aperture. -/
structure Chart where
  U : Set AsymptoticVector3
  collar : AsymptoticVector3 → 𝓡
  launch : 𝓡
  axes : FieldOn GramTriple
  A : FieldOn AsymptoticMatrix3

variable [p : Params]

/-- A power of κ. -/
abbrev high (q : ℝ) := Real.exp (p.B 800 * q)

/-- Price at a small growth exponent (smaller at larger q, in our applications). -/
abbrev slow (q : ℚ) := Real.exp (p.S q)

/-- A power of the shear parameter. -/
abbrev swift (q : ℝ) := Real.exp (p.B 700 * q)

/-- Spatial directions, with a narrower price vertically. -/
def steps (q : ℝ) (b : ℚ) : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ (high q)⁻¹ ∧ ‖v 2‖ ≤ (cost b)⁻¹}

section
open Filter Topology

variable {q q' : ℝ} {b b' : ℚ}

theorem steps_subset (h : (high q)⁻¹ ≤ (high q')⁻¹)
    (k : (cost b)⁻¹ ≤ (cost b')⁻¹) :
    steps q b ⊆ steps q' b' :=
  fun _ hx => ⟨hx.1.trans h, hx.2.trans k⟩

theorem steps_nhds : steps q b ∈ 𝓝 0 := by
  have hp : 0 < min (high q)⁻¹ (cost b)⁻¹ := by
    unfold high cost; positivity
  refine mem_of_superset (Metric.closedBall_mem_nhds _ hp) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right, le_min_iff] at hv
  exact ⟨hv.1, (norm_le_pi_norm _ _).trans hv.2⟩

theorem steps_zero : (0 : AsymptoticVector3) ∈ steps q b := mem_of_mem_nhds steps_nhds

theorem steps_smul {t : 𝓡} {v} (ht : ‖t‖ ≤ 1) (hv : v ∈ steps q b) :
    t • v ∈ steps q b := by
  refine ⟨le_trans ?_ hv.1, le_trans ?_ hv.2⟩
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  · rw [Pi.smul_apply, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht

theorem steps_region {U : Set AsymptoticVector3} (stable : ∀ x ∈ U, ∀ v ∈ steps q b, x + v ∈ U) :
    DiscRegion 𝓡 U (steps q b) :=
  ⟨steps_nhds, fun _ _ hx hv _ ht => stable _ hx _ (steps_smul ht.le hv)⟩

end

/-- Both inclinations used to program the two polarizations. -/
def inclination (k : Fin 2) : Flag :=
  ((1, k.val * cpowN (p.B 800 * (-1.23))), (0, 1))

lemma det_incl (k) : (inclination k).det = 1 := by
  simp [inclination, Flag.det, Flag.x, Flag.y]

namespace Chart

variable (c : Chart)

/-- Entire short-play interval (begins before `wide`). -/
abbrev tape := Icc c.launch finish

abbrev floor := c.tape ×ˢ c.U

abbrev studio := wide ×ˢ c.U

abbrev box (q : ℝ) (b : ℚ) := Box.jet c.U (steps q b)

def shape (x : AsymptoticVector3) (t : 𝓡) := (c.axes (t, x)).shape

/-- Shape tangent for relative frame variation `m`. -/
def dshape (x : AsymptoticVector3) (m : 𝓡 → AsymptoticMatrix3) (t : 𝓡) := (c.axes (t, x)).dshape (m t)

/-- Inclined columns. -/
def tri (k : Fin 2) (p : Event) := (c.axes p).rotate (inclination k)

def g (k : Fin 2) (x : AsymptoticVector3) (t : 𝓡) := (c.tri k (t, x)).shape

/-- Clock integrating Q in the inclination. -/
def clock (k : Fin 2) (x : AsymptoticVector3) := Shape.clock (c.g k x) c.launch

/-- Common working patch. -/
structure Patch : Prop where
  openU : OpenRep c.U
  stable : ∀ x ∈ c.U, ∀ v ∈ steps 0.01 800.2, x + v ∈ c.U
  collar : Tab (c.box 0.01 800.2) c.collar 1

/-!
## Short-path geometry assumptions

The moment programming uses the *actual size* (growth norm) of the clock displacement
and of the shape, in two inclinations. We also ask for some disc
widths for the spatially varying programs.
-/

/-- Dwell scale. -/
abbrev H := cost 525
abbrev loss := slow 207.99
abbrev dwell := Icc (hand (-12)) (hand 12)

/-- Later: all shapes are moderate in the displaced variables. -/
structure Later (g : Shape) (y z : 𝓡) : Prop where
  mQ : ‖g.Q‖ ≤ loss * H^2
  base : (cost 690)⁻¹ ≤ ‖g.Q‖
  eta : ‖g.η‖ ≤ high 0.84
  mr : ‖g.r‖ ≤ loss * H^3
  displacement : ‖y‖ ≤ loss * H^3
  clock : ‖z‖ ≤ loss * H^2

/-- Earlier: clocks separate or shapes are moderate (apart
from a deep regime where mere size will suffice). -/
structure Earlier (g : Shape) (y z : 𝓡) : Prop where
  depth : ‖g.D‖ ≤ loss * H⁻¹
  cases :
    (‖g.D‖ ≤ high (-0.05) ∧ high 0.05 ≤ ‖g.r‖) ∨
    (‖y‖ ≤ loss * ‖g.r‖ ∧
      ‖g.Q‖ ≤ loss * max (H^2) ‖z‖ ∧
      ‖g.r‖^2 ≤ loss * (max (H^2) ‖z‖)^3)

/-- Angular-coordinate displacement from hand 0. -/
def y (k : Fin 2) (x : AsymptoticVector3) (t : 𝓡) :=
  (c.g k x t).η - (c.g k x (hand 0)).η

/-- Clock displacement from hand 0. -/
def z (k : Fin 2) (x : AsymptoticVector3) (t : 𝓡) :=
  c.clock k x t - c.clock k x (hand 0)

/-- Size bounds: the earlier and later regimes overlap in `dwell`. -/
structure Window (k : Fin 2) (x : AsymptoticVector3) : Prop where
  cap : ∀ t ∈ c.tape, ‖(c.g k x t).Q‖ ≤ high 0.83
  later : ∀ t ∈ wide, Later (c.g k x t) (c.y k x t) (c.z k x t)
  earlier : ∀ t ∈ Icc c.launch (hand 12), Earlier (c.g k x t) (c.y k x t) (c.z k x t)
  dwell : ∀ t ∈ dwell, loss⁻¹ * H^2 ≤ ‖(c.g k x t).Q‖

/-- Moving fields we need to be analytic on some discs. -/
def lit (k : Fin 2) (x : Event) :=
  let g := c.g k x.2 x.1
  ((c.axes x, c.A x), g, g.Q⁻¹, g.D⁻¹)

/-- Analytic widths on the short play (always spatial; also temporal
in the necessary interior ranges with two regimes). -/
structure Lit (k : Fin 2) : Prop where
  /-- Hatted axes on an open time run. -/
  run : ∃ I, IsOpen I ∧ I.OrdConnected ∧ c.tape ⊆ I ∧ RegularOn (c.lit k) (I ×ˢ c.U)
  bound : ∀ x ∈ c.floor, ‖c.lit k x‖ ≤ cost 800.1
  spatial : ∀ x ∈ c.floor, ∀ v ∈ steps 0.01 800.24,
    Disc fun z => c.lit k (x.1, x.2 + z • v)
  temporal : ∀ x ∈ c.U, ∀ t ∈ Icc (c.launch + margin) (hand 12),
    ∀ v : 𝓡, ‖v‖ ≤ (slow 207.98)⁻¹ →
    Disc fun z => c.lit k (t + z * v, x)
  late : ∀ x ∈ c.U, ∀ t ∈ Icc (hand (-12)) (finish - gap 680.97),
    ∀ v : 𝓡, ‖v‖ ≤ (cost 698)⁻¹ →
    Disc fun z => c.lit k (t + z * v, x)

/-- Track geometry. -/
structure Motion : Prop where
  lead : c.launch + margin ≤ hand (-12)
  unit : ‖c.launch‖ ≤ 1
  valid : ∀ x ∈ c.floor, (c.axes x).Valid
  track : ∀ x ∈ c.U, ∀ t ∈ wide,
    HasDerivAt (fun s => c.axes (s, x)) ((c.axes (t, x)).push (c.A (t, x))) t
  trace : ∀ x ∈ c.studio, (c.A x).trace = 0
  lit : ∀ k, c.Lit k
  window : ∀ k, ∀ x ∈ c.U, c.Window k x

end Chart

/-!
## Static lens bins

We take focus times in the permitted range. Given a desired slope
for each focus, we can call bins constant in space on each aperture.
We also get slopes for working across the whole patch, analytic
at our rates and still within the desired width.
-/

section
variable {J : Type} [Index J]

abbrev focusRange := Icc (hand 16) (finish - gap 612)

/-- Timing on a column family. -/
structure Timing (f : J → 𝓡) : Prop where
  size : ‖Index.size J‖ ≤ cost 697
  varies : Varies f
  mem : ∀ j, f j ∈ focusRange

/-- Lens slopes close to ideal: budget, binpoint bound, price of error. -/
abbrev bank := high 0.82 * cost 700.5
abbrev rim := high 0.82 * cost 701
abbrev error := high 0.82 * swift (-1)

/-- Price to apply binning. -/
abbrev Target (c : Chart) (b₀ : J → AsymptoticVector3 → 𝓡) :=
  Bill (c.box 0.013 800.28) b₀ bank

/-- Lens appointments for a family. The kick pitch `b` can vary in
space but agrees with the binpoint (`aim`) on the `mask` aperture. -/
structure Grid (ν : Type) where
  focus : ν → 𝓡
  aim : ν → 𝓡
  b : ν → AsymptoticVector3 → 𝓡
  mask : ν → AsymptoticVector3 → 𝓡

namespace Grid
variable {ν : Type} [Index ν]

structure OK (c : Chart) (g : Grid ν) : Prop where
  size : ‖Index.size ν‖ ≤ cost 701.1
  timing : Varies g.focus
  mem : ∀ j, g.focus j ∈ focusRange
  call : Varies g.aim
  rim : ∀ j, ‖g.aim j‖ ≤ rim
  price : Bill (c.box 0.016 800.32) g.b bank
  mask : Bill (c.box 0.016 800.32) g.mask 1
  values : ∀ i, ∀ x ∈ c.U, g.mask i x ∈ Icc 0 1
  collar : ∀ i, ∀ x ∈ c.U, g.mask i x ≠ 0 → 0.4 ≤ c.collar x
  plateau : ∀ i, ∀ x ∈ c.U, g.mask i x ≠ 0 → g.b i x = g.aim i

/-- Issued in response to pitch (slope) requests. -/
structure Issued {K : Type} [Index K] (c : Chart) (f : J → 𝓡)
    (b₀ : J → AsymptoticVector3 → 𝓡) (g : Grid (J × K)) : Prop extends OK c g where
  focus : ∀ i, g.focus i = f i.1
  error : Bill (c.box 0.016 800.32) (fun i => g.b i - b₀ i.1) error

end Grid

end

/-!
## Synthesis target

A column family of desired TF profiles, coefficient weights
and external signal inputs. No spatial support hypothesis is
needed on the profiles; the weight can include aperture and
station tapers.
-/

/-- Pressure prescription. Each column j pairs a sensor and actuator
plane profile, plus a weight (applied once, not squared) and
coefficients (`pin`) for external signals. -/
structure Source (J σ : Type) where
  sensor : J → FieldOn AsymptoticMatrix3
  actor : J → FieldOn AsymptoticMatrix3
  pin : J → σ → AsymptoticVector3 → 𝓡
  weight : J → AsymptoticVector3 → 𝓡

namespace Chart
variable (c : Chart)

/-- Propagate in-plane trace from an endpoint. -/
def extend (a : 𝓡) (M : FieldOn AsymptoticMatrix3) (p : Event) : AsymptoticMatrix3 :=
  planeExtend c.A (fun q => (c.axes q).d) a M p

end Chart

namespace Source
variable {J σ : Type} (S : Source J σ)

/-- Target sensor after plane-trace extension. -/
def microphone (c : Chart) (j : J) : FieldOn AsymptoticMatrix3 :=
  c.extend finish (S.sensor j)

/-- Target actuator after plane-trace extension and weighting. -/
def speaker (c : Chart) (j : J) (p : Event) : AsymptoticMatrix3 :=
  S.weight j p.2 • c.extend start (S.actor j) p

/-- Rate of inputs (including external pins and weights). -/
abbrev spec := Drum.temp wide finalPace (steps 0.012 800.49) ∅ 0

abbrev budget := cost 698

variable [Index J] [Index σ]

/-- Admissible unextended profiles. `M` is their TF part. -/
structure Program (c : Chart) (M : J → FieldOn AsymptoticMatrix3) : Prop where
  bill : ∃ I, IsOpen I ∧ I.OrdConnected ∧ wide ⊆ I ∧
    Bill (spec.box ⟨I, c.U⟩) M budget
  plane : ∀ j, ∀ p ∈ c.studio, STF (M j p) ∧ M j p *ᵥ (c.axes p).d = 0

/-- Priced and supported on the correct sides of the focus times. -/
structure OK (c : Chart) (f : J → 𝓡) : Prop where
  sensor : Program c S.sensor
  actor : Program c S.actor
  pin : Bill (spec.spatial c.U) (Function.uncurry S.pin) budget
  weight : Bill (spec.spatial c.U) S.weight budget
  aperture : ∀ j, ∀ x ∈ c.U, S.weight j x ≠ 0 → 0.9 ≤ c.collar x
  left : ∀ j, ∀ p ∈ c.studio, S.sensor j p ≠ 0 →
    p.1 < f j - gap 697
  right : ∀ j, ∀ p ∈ c.studio, S.actor j p ≠ 0 →
    f j + gap 697 < p.1 ∧ p.1 < finish - gap 680.9

end Source

/-!
## The pre-lens oracle

Each appointment supplies two readings on pre-lens histories in
the reference flag, decomposed into retarded and advanced tests.
The signal hypothesis applies to three explicit test variations on
each side and **in each flag**.

Thus the oracle need not know which inclination will be used in
sensor synthesis or actuator synthesis; these need not be the same
inclination.
-/

/-- For each appointment, two readings (`false`: sensor,
`true`: actuator). The latter operates on advanced tests. -/
abbrev Oracle (ν : Type) := ν → AsymptoticVector3 → Bool → Hearing

/-- Test bump specifications (one bump, used on either side). -/
structure Toot (bump : 𝓡 → 𝓡) : Prop where
  reg : Regular bump
  unit : ∀ z, JetBound {v | ‖v‖ ≤ 1} bump z 1
  values : ∀ z, bump z ∈ Icc 0 1
  support : ∀ z, bump z ≠ 0 → z ∈ Icc 1 2
  plateau : ∀ z ∈ Icc 1.4 1.6, bump z = 1

/-- Signal time width; narrow relative to the shear. -/
abbrev accent := cpowN (p.B 700 * (-1.002))

namespace Chart
variable (c : Chart)

/-- Test-variation integration endpoint. -/
def tip (s : Bool) : 𝓡 := if s then finish else c.launch

/-- Width in clock coordinates, in flag k. -/
def width (k : Fin 2) (x : AsymptoticVector3) (f : 𝓡) :=
  (c.g k x f).Q * accent

/-- Clock-axis waveform in the signal test. -/
def toot (bump : 𝓡 → 𝓡) (k : Fin 2) (x : AsymptoticVector3) (f : 𝓡) (s : Bool)
    (j : ℕ) (z : 𝓡) : 𝓡 :=
  let w := c.width k x f
  let y := (z - c.clock k x f) / w
  ((c.g k x f).r / w) * bump (if s then y else -y) * y^j

/-- Test variation from a clock waveform `v`, in that flag.
This will detect the surviving pure tangent in the bracket. Agrees
definitionally with `ShearTransfer.pulse` when we make the chart and point
into an RL scene (in this flag). -/
def pulse (k : Fin 2) (x : AsymptoticVector3) (s : Bool) (v : 𝓡 → 𝓡) (t : 𝓡) : Shape :=
  let g := c.g k x
  let i u := 2 * (g u).D * deriv v (c.clock k x u)
  let j u := (g u).Q * intervalIntegral (c.tip s) u i
  let h := intervalIntegral (c.tip s) t j
  (((g t).Q * h,
    (g t).η * h - intervalIntegral (c.tip s) t (fun u => (g u).η * j u)), 0)

/-- Reading after changing flag back. -/
def listen (k : Fin 2) (x : AsymptoticVector3) (s : Bool) (l : Hearing) (v : 𝓡 → 𝓡) :=
  l (c.shape x) (fun t =>
    (inclination k).inv.drotate (c.g k x t) (c.pulse k x s v t))

end Chart

namespace Oracle
variable (c : Chart) (bump : 𝓡 → 𝓡) {ν : Type} (g : Grid ν) (O : Oracle ν)

/-- Signal reading (at reference) for overtone j in inclination θ,
as a field on the whole patch. -/
def k (θ : Fin 2) (s : Bool) (j : ℕ) (i : ν) (x : AsymptoticVector3) :=
  c.listen θ x s (O i x s) (c.toot bump θ x (g.focus i) s j)

abbrev radius := (cost 800.5)⁻¹

variable [Index ν]

/-- The zeroth reading never vanishes and controls the others;
analytic widths. -/
structure Sound (K : ℕ → ν → AsymptoticVector3 → 𝓡) : Prop where
  joint : ∀ j ≤ 2,
    NearlyInternalOn (fun p => K j (Index.decode p.1) p.2) ((Index.count ν).idx ×ˢ c.U)
  disc : ∀ j ≤ 2, ∀ i, ∀ x ∈ c.U, ∀ v ∈ steps 0.976 800.8,
    Disc fun z => K j i (x + z • v)
  lower : ∀ i, ∀ x ∈ c.U, radius ≤ ‖K 0 i x‖
  ratio : ∀ j ≤ 2, ∀ i, ∀ x ∈ c.U, ∀ y ∈ c.U,
    ‖K j i y‖ ≤ swift 0.1 * ‖K 0 i x‖

/-- Oracle promises. Besides the local analytic response
and signal strength we need a causality property of the
sensor reading (here only at reference). -/
structure OK : Prop where
  hearing : ∀ i, ∀ x ∈ c.U, ∀ s,
    (O i x s).OK c.tape (c.shape x) radius
  sensor : ∀ i, ∀ x ∈ c.U, ∀ {v w}, EqOn v w (Icc c.launch (g.focus i)) →
    O i x false (c.shape x) v = O i x false (c.shape x) w
  signal : ∀ θ s, Sound c (O.k c bump g θ s)

end Oracle

/-!
## Track scripts

Each branch uses four preparatory triples of strokes. All parameters
are constant (per branch), except weights and a weak-slot
eligibility mask on each triple.
-/

/-- Constant triple parameters. In inclination `tilt`, do a strong
clock shear of slope L. In a relative flag determined by pitch b,
do a weak shear of slope `kick`. Then in the original inclination
do a shear of slope −L. -/
structure Triple where
  tilt : Fin 2
  L : 𝓡
  b : 𝓡
  kick : 𝓡

abbrev Script := Fin 4 → Triple

/-- The output of programming, before aperture placement.

A branch (`ι`) goes to an appointment (`ν`). It has a script; mask
for each triple; coefficient for the sensor/actuator product;
coefficients of external signals (`σ`) sent to the actuator. -/
structure Book (ι ν σ : Type) where
  date : ι → ν
  script : ι → Script
  weak : ι → Fin 4 → AsymptoticVector3 → 𝓡
  coeff : ι → AsymptoticVector3 → 𝓡
  pin : ι → σ → AsymptoticVector3 → 𝓡

namespace Triple

/-- First and third stroke frame. -/
def flag (r : Triple) := inclination r.tilt

/-- Weak stroke frame. -/
def weak (r : Triple) : Flag :=
  r.flag.compose (Flag.kicker r.b)

def word (r : Triple) : Fin 3 → Shear :=
  ![(r.flag, r.L), (r.weak, r.kick), (r.flag, -r.L)]

structure OK (r : Triple) : Prop where
  slope : ‖r.L‖ ≤ swift 1.058
  pitch : ‖r.b‖ ≤ high 0.87
  kick : ‖r.kick‖ ≤ (cost 801)⁻¹

structure ListOK {ι : Type} [Index ι] (r : ι → Triple) : Prop where
  tilt : Select fun i => (r i).tilt
  slope : Varies fun i => (r i).L
  pitch : Varies fun i => (r i).b
  kick : Varies fun i => (r i).kick
  ok : ∀ i, (r i).OK

/-- Eligibility for good low temporal rates at the weak stroke. -/
def Low (c : Chart) (r : Triple) (x : AsymptoticVector3) :=
  ∀ t ∈ Icc c.launch (hand 1),
    let g := c.g r.tilt x t
    ‖r.L * g.Q‖ ≤ slow 207.4 * max ‖g.r‖ ‖g.η + r.L * c.clock r.tilt x t - r.b‖

end Triple

/-- Twelve preparatory strokes `(flag, amplitude)` in reference columns. -/
def Script.word (r : Script) : Fin 12 → Shear :=
  fun i => (r (@Fin.divNat 4 3 i)).word (@Fin.modNat 4 3 i)

namespace Book
variable {ι ν σ : Type} (B : Book ι ν σ)

/-- Nonzero input on at least one of the two channels. -/
def Used (i : ι) (x : AsymptoticVector3) : Prop :=
  B.coeff i x ≠ 0 ∨ ∃ k, B.pin i k x ≠ 0

abbrev budget := cost 801.2

abbrev box (c : Chart) := c.box 0.977 800.9

variable [Index ι] [Index ν] [Index σ]

structure OK (c : Chart) (g : Grid ν) : Prop where
  size : ‖Index.size ι‖ ≤ budget
  date : Change B.date
  triple : ∀ j, Triple.ListOK fun i => B.script i j
  weak : ∀ j, Bill (c.box 0.92 800.6) (fun i => B.weak i j) 1
  values : ∀ i j, ∀ x ∈ c.U, B.weak i j x ∈ Icc 0 1
  low : ∀ i j, ∀ x ∈ c.U, B.weak i j x ≠ 0 → (B.script i j).Low c x
  coeff : Bill (box c) B.coeff budget
  pin : Bill (box c) (Function.uncurry B.pin) budget
  aperture : ∀ i, ∀ x ∈ c.U, B.Used i x →
    g.mask (B.date i) x = 1 ∧ ∀ j, B.weak i j x = 1

end Book

/-!
## Testimony at a patch label

Ultimately the branch readings are realized by sensor and actuator
*density tensors*. For comparing the kernels it is enough to work
with densities on a suffix, testing with variations that are zero
up to its start.
-/

namespace Script
variable (r : Script) (c : Chart) (x : AsymptoticVector3)

/-- Shape after preparation. -/
def shape :=
  Shear.playFrom r.word c.launch (c.shape x) (Fin.last 12)

/-- Test after preparation. -/
def test (s : Bool) (m : 𝓡 → AsymptoticMatrix3) :=
  Shear.dplayFrom r.word c.launch (c.tip s) (c.shape x) (c.dshape x m) (Fin.last 12)

end Script

namespace Book
variable {ι ν σ : Type} (B : Book ι ν σ)

/-- Hear a probe variation after preparation. -/
def read (c : Chart) (x : AsymptoticVector3) (O : Oracle ν)
    (i : ι) (s : Bool) (m : 𝓡 → AsymptoticMatrix3) : 𝓡 :=
  O (B.date i) x s ((B.script i).shape c x) ((B.script i).test c x s m)

end Book

/-- Admissible test. -/
structure Probe (c : Chart) (a : 𝓡) (m : 𝓡 → AsymptoticMatrix3) : Prop where
  ni : NearlyInternalOn m c.tape
  trace : ∀ t ∈ c.tape, (m t).trace = 0
  silent : ∀ t ∈ Icc c.launch a, m t = 0

/-- Sensor (with script weight included), actuator (used also
for external pin) on one label. -/
structure Cast (ι : Type) where
  sensor : ι → 𝓡 → AsymptoticMatrix3
  actor : ι → 𝓡 → AsymptoticMatrix3

namespace Cast
variable {ι ν σ : Type}

structure Side [Index ι] (c : Chart) (x : AsymptoticVector3)
    (a : 𝓡) (d : ι → 𝓡 → AsymptoticMatrix3) : Prop where
  joint : NearlyInternalOn (fun p => d (Index.decode p.1) p.2)
    ((Index.count ι).idx ×ˢ Icc a finish)
  plane : ∀ i, ∀ t ∈ span, d i t *ᵥ (c.axes (t, x)).d = 0

/-- Realization of readings. The integration covers the suffix
from a. The actor need only testify on used branches, since
elsewhere the matching sensor testifies with zero. -/
structure Testimony [Index ι] (D : Cast ι) (c : Chart) (x : AsymptoticVector3)
    (a : 𝓡) (B : Book ι ν σ) (O : Oracle ν) : Prop where
  sensor : Side c x a D.sensor
  actor : Side c x a D.actor
  negative : ∀ i, ∀ m, Probe c a m →
    intervalIntegral a finish (fun t => contract (D.sensor i t) (m t)) =
      B.coeff i x * B.read c x O i false m
  positive : ∀ i, B.Used i x → ∀ m, Probe c a m →
    intervalIntegral a finish (fun t => contract (D.actor i t) (m t)) = B.read c x O i true m

end Cast

/-!
## Exact unmarked kernels

The specification of a successful program: given any realization
of the readings, the resulting densities give the exact target
kernels pointwise (and a cancellation against low-interval beats).
-/

section
variable {ι ν J σ : Type} [Index ι] [Index J]

/-- Compatibility of the low pressure interval. -/
structure Wake (c : Chart) (l : Loop) : Prop where
  left : l.a ∈ Icc (c.launch + margin) (hand (-12))
  right : l.b = hand (-1)
  width : l.width = Real.exp (-p.S 206)

/-- Kernel equalities on a patch label. `kernel` tests the actuator
index pair with an arbitrary matrix (thus asserts a rank-four
tensor equality between sums). `kill` pairs a low-interval test
against sensors to get zero output on actuators. -/
structure Sync (c : Chart) (x : AsymptoticVector3) (l : Loop)
    (S : Source J σ) (B : Book ι ν σ) (D : Cast ι) : Prop where
  kernel : ∀ t ∈ span, ∀ s ∈ span, ∀ Z,
    (total fun i => contract (D.actor i t) Z • D.sensor i s) =
      total fun j => contract (S.speaker c j (t, x)) Z • S.microphone c j (s, x)
  signal : ∀ t ∈ span, ∀ k,
    (total fun i => B.pin i k x • D.actor i t) =
      total fun j => S.pin j k x • S.speaker c j (t, x)
  kill : ∀ m : 𝓡 → AsymptoticMatrix3, l.Beat m → (∀ t ∈ l.span, (m t).trace = 0) →
    m l.a = 0 → m l.b = 0 → ∀ t ∈ span,
      (total fun i =>
        intervalIntegral l.a l.b (fun s => contract (D.sensor i s) (m s)) • D.actor i t) = 0

/-- Sync for all realizations. -/
def Book.Programs (B : Book ι ν σ) (c : Chart) (O : Oracle ν) (S : Source J σ) :=
  ∀ x ∈ c.U, ∀ l, Wake c l →
    ∀ D : Cast ι, D.Testimony c x l.a B O → Sync c x l S B D

end

/-!
## Uniform data of the program construction
-/

/-- Bins and scripts. The full branch index is the product of the
source index with these two. -/
class Kit where
  Bin : Type
  Code : Type
  binIndex : Index Bin
  codeIndex : Index Code
  bump : 𝓡 → 𝓡

attribute [implicit_reducible, instance] Kit.binIndex Kit.codeIndex

variable [Kit]

/-- Appointment index. -/
abbrev Date (J : Type) := J × Kit.Bin

/-- Branch index. -/
abbrev Branch (J : Type) := Date J × Kit.Code

/-!
## Track synthesis theorem

Construction sequence:

* take patch, timing, and lens-bin requests;
* issue a grid of lens appointments;
* take an oracle for this grid and source programs;
* build book (branch prescriptions, ready for aperture placement);
* given realizations of its readings, invoke synchronization.
-/

/-- Can use the oracle to program sources. -/
def Seal (c : Chart) {J : Type} [Index J] (f : J → 𝓡) (g : Grid (Date J)) :=
  c.Motion →
  ∀ O : Oracle (Date J), O.OK c Kit.bump g →
  ∀ {σ : Type} [Index σ] (S : Source J σ), S.OK c f →
    ∃ B : Book (Branch J) (Date J) σ, B.OK c g ∧ B.Programs c O S

/-- The track synthesis result (`make` proves this). -/
class Theory : Prop where
  toot : Toot Kit.bump
  issue {c : Chart} {J : Type} [Index J] {f : J → 𝓡} {b₀} :
    c.Patch → Timing f → Target c b₀ →
    ∃ g : Grid (Date J), g.Issued c f b₀ ∧ Seal c f g

end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
