module

public import OAI.Analysis.AsymptoticField.Hyperfinite.ScheduleSignatures
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Definition
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
public import OAI.Analysis.AsymptoticField.Thicken
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
Conventions throughout:

* `Bool` indexes the two rooms (spools) of this particular comparison.
  Coordinate 2 is longitudinal; 0 and 1 are transverse.
* Work on the longitudinally lifted labels, globally (including
  outside the actual label tubes), with periodicity.
* `.OK` = admissibility. `.NIFam` = near-internal dependence of a family
  (for fields, jointly in family parameter and point). `.Plot` =
  pointwise analytic dependence on a disc parameter.
  `.Disk` = plot of admissible data. For NI and plots of operator
  channels we test on admissible inputs.
* Only in the bigger regime does a `Scene` need a chart with physical
  meaning. Even then we don't ask chart witnesses to vary analytically
  on plots.
-/

/-! ## Instantaneous data and equations -/

section
variable {Y : Type} {Y₀ : ℕ → Type}

/-- The transverse square of radius `s`, lifted. -/
abbrev tube (s : 𝓡) : Set AsymptoticVector3 := Asymptotic.Wind.strip s

/-- Support in the transverse square of radius `s`. -/
def InTube [Zero Y] (f : AsymptoticVector3 → Y) (s : 𝓡) : Prop :=
  Function.support f ⊆ tube s

/-- Bandwidth ≤ 1/r (defined via analyticity along lines). -/
structure Band [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (r : ℝ) (f : AsymptoticVector3 → Y) (A : ℝ) : Prop where
  pos : 0 < r
  periodic : Function.Periodic f (asymptoticUnitVec 2)
  ni : NearlyInternal f
  line (p : AsymptoticVector3) {v : AsymptoticVector3} : ‖v‖ ≤ r → Disc (fun z : 𝓡 => f (p + z • v))
  bound (p : AsymptoticVector3) : ‖f p‖ ≤ A

end

/-- Evaluation parameters in shallow reference labels. L bounds the
local geometry (a small power depending on block depth), while R is an
arbitrarily high bandwidth. -/
structure EvalParams where
  L : ℝ
  R : ℝ
  /-- Spatial cutoff on the displacement part of the RHS. -/
  χ : AsymptoticVector3 → 𝓡
  one_lt : 1 < L
  large : L ^ 32 ≤ R
  band : Band 1 χ 1
  supp : InTube χ (3/4)
  one {p} : p ∈ tube (5/8) → χ p = 1

/-- Trajectory state in shallow labels: displacement x and covector N.
The vector-like state space is deliberately unrestricted. -/
abbrev State := Bool → AsymptoticVector3 → AsymptoticVector3 × AsymptoticVector3

def State.x (w : State) (b : Bool) (p : AsymptoticVector3) := (w b p).1

def State.N (w : State) (b : Bool) (p : AsymptoticVector3) := (w b p).2

def State.X (w : State) (b : Bool) (p : AsymptoticVector3) := p + w.x b p

/-- State domain for small-time evaluation. -/
structure State.OK (e : EvalParams) (w : State) : Prop where
  bx (b) : Band e.R⁻¹ (w.x b) (e.L⁻¹ ^ 6)
  bN (b) : Band e.R⁻¹ (w.N b) e.R
  dx (b : Bool) (p) : ‖jacobianWithin univ (w.x b) p‖ ≤ e.L⁻¹ ^ 6
  supp (b) : InTube (w b) (3/4)

/-- Additional state constraint for physical evaluation at larger times. -/
def State.SmallCurl (e : EvalParams) (w : State) : Prop :=
  ∀ b p, ‖ccurl univ (w.N b) p‖ ≤ e.L⁻¹ ^ 24

/-- Parameter bound in the two versions (tiny-clock vs physical). -/
def EvalParams.radius (e : EvalParams) (big : Bool) : ℝ :=
  if big then e.L ^ 2 else e.R⁻¹ ^ 6

/-- State eligibility depending on the regime (big clock?). -/
structure State.Good (e : EvalParams) (big : Bool) (w : State) : Prop where
  ok : w.OK e
  curl : big = true → w.SmallCurl e

/-- Dependence on an extra disc parameter (pointwise analytic). -/
def State.Plot (w : 𝓡 → State) : Prop :=
  ∀ b p, Disc (fun z => w z b p)

def State.NIFam {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀]
    (w : ι → State) (s : Set ι) : Prop :=
  ∀ b, NearlyInternalOn (fun q : ι × AsymptoticVector3 => w q.1 b q.2) (s ×ˢ univ)

/-- Planar restriction at order zero. -/
def State.Planar (w : State) : Prop :=
  (∀ b p, w.x b p 2 = 0) ∧ (∀ b p i, i ≠ 2 → w.N b p i = 0)

structure State.Disk (e : EvalParams) (w : 𝓡 → State) : Prop where
  ok {z} : ‖z‖ < 1 → (w z).OK e
  plot : State.Plot w

/-- Fixed material stress data. Here the weight absorbs a small
tension parameter and the normalization of the string tangent; W is
almost horizontal and d is a scalar guard against small denominators. -/
structure Force where
  a : Bool → AsymptoticVector3 → 𝓡
  W : Bool → AsymptoticVector3 → AsymptoticVector3
  d : Bool → AsymptoticVector3 → 𝓡

structure Force.OK (e : EvalParams) (F : Force) : Prop where
  ba (b) : Band e.R⁻¹ (F.a b) (e.R⁻¹ ^ 3)
  bW (b) : Band e.R⁻¹ (F.W b) 1
  bd (b) : Band e.R⁻¹ (F.d b) 1
  thin (b : Bool) (p) : ‖F.W b p 2‖ ≤ e.L⁻¹ ^ 6
  guard (b : Bool) (p) : max ‖F.W b p‖ ‖F.d b p‖ = 1
  supp (b) : InTube (F.a b) (3/4)

variable {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀]

structure Force.NIFam (F : ι → Force) (s : Set ι) : Prop where
  a (b) : NearlyInternalOn (fun q : ι × AsymptoticVector3 => (F q.1).a b q.2) (s ×ˢ univ)
  W (b) : NearlyInternalOn (fun q : ι × AsymptoticVector3 => (F q.1).W b q.2) (s ×ˢ univ)
  d (b) : NearlyInternalOn (fun q : ι × AsymptoticVector3 => (F q.1).d b q.2) (s ×ˢ univ)

structure Force.Plot (F : 𝓡 → Force) : Prop where
  a (b : Bool) (p) : Disc (fun z => (F z).a b p)
  W (b : Bool) (p) : Disc (fun z => (F z).W b p)
  d (b : Bool) (p) : Disc (fun z => (F z).d b p)

structure Force.Disk (e : EvalParams) (F : 𝓡 → Force) : Prop where
  ok {z} : ‖z‖ < 1 → (F z).OK e
  plot : Force.Plot F

/--
Instantaneous geometry input. For physical evaluation, A is the
nominal Jacobian matrix, B its inverse, h the size of its transverse
columns, P the Leray projection represented in label variables (at
least on a square). The gate, then one, allows suppressing an event.
-/
structure Scene where
  A : Bool → AsymptoticVector3 → AsymptoticMatrix3
  B : Bool → AsymptoticVector3 → AsymptoticMatrix3
  h : 𝓡
  P : (Bool → AsymptoticVector3 → AsymptoticVector3) → Bool → AsymptoticVector3 → AsymptoticVector3
  gate : 𝓡

namespace Scene

/-- Inputs for the projection. -/
structure Source (e : EvalParams)
    (f : Bool → AsymptoticVector3 → AsymptoticVector3) (M : ℝ) : Prop where
  band (b) : Band e.R⁻¹ (f b) M
  supp (b) : InTube (f b) (3/4)

/-- Geometry and linear operator estimates. Note that P, which
need not preserve support, need not specify a good linear operator
on any space bigger than the space of supported fields. -/
structure OK (e : EvalParams) (k : Scene) : Prop where
  bA (b) : Band e.L⁻¹ (k.A b) e.L
  bB (b) : Band e.L⁻¹ (k.B b) e.L
  h_pos : 0 < k.h
  h_le : ‖k.h‖ ≤ e.L
  h_inv : ‖k.h⁻¹‖ ≤ e.L
  horiz (b : Bool) (p : AsymptoticVector3)
    (v : AsymptoticVector3) : v 2 = 0 → ‖k.A b p *ᵥ v‖ = ‖k.h‖ * ‖v‖
  gate_le : ‖k.gate‖ ≤ 1
  map {f M} : Source e f M → ∀ b, Band e.R⁻¹ (k.P f b) (e.L * M)
  add {f g M N} : Source e f M → Source e g N → k.P (f + g) = k.P f + k.P g
  smul (a : 𝓡) {f M} : Source e f M → k.P (a • f) = a • k.P f

/-- NI test on a family of scenes. We allow pulling it back along
any NI parameter map when testing the projection. -/
structure NIFam (e : EvalParams) (k : ι → Scene) (s : Set ι) : Prop where
  A (b) : NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).A b q.2) (s ×ˢ univ)
  B (b) : NearlyInternalOn (fun q : ι × AsymptoticVector3 => (k q.1).B b q.2) (s ×ˢ univ)
  h : NearlyInternalOn (fun i => (k i).h) s
  gate : NearlyInternalOn (fun i => (k i).gate) s
  P {J : Type} {J₀ : ℕ → Type} [Model J J₀] {g : J → ι} {s' : Set J}
      (hg : NearlyInternalOn g s') (hm : MapsTo g s' s)
      {f : J → Bool → AsymptoticVector3 → AsymptoticVector3}
        (hf : ∀ b, NearlyInternalOn (fun q : J × AsymptoticVector3 => f q.1 b q.2) (s' ×ˢ univ))
      {M} (hs : ∀ j ∈ s', Source e (f j) M) :
    ∀ b, NearlyInternalOn (fun q : J × AsymptoticVector3 => (k (g q.1)).P (f q.1) b q.2) (s' ×ˢ univ)

/-- Sufficient disc tests on a scene family, for varying on an analytic disc.
The scale `h` will usually be constant. -/
structure Plot (e : EvalParams) (k : 𝓡 → Scene) : Prop where
  A (b : Bool) (p) : Disc (fun z => (k z).A b p)
  B (b : Bool) (p) : Disc (fun z => (k z).B b p)
  hinv : Disc (fun z => (k z).h⁻¹)
  gate : Disc (fun z => (k z).gate)
  P {f M} : Source e f M → ∀ b p, Disc (fun z => (k z).P f b p)

/-! ## Instantaneous right-hand side

Interpretations in comments refer to the physically charted case, on
the relevant tubes, in the nominal chart (without further rigid motion).
-/

variable (k : Scene) (w : State)

/-- Parcel Jacobian (from labels). -/
def J (b : Bool) (p : AsymptoticVector3) : AsymptoticMatrix3 :=
  k.A b (w.X b p) * (1 + jacobianWithin univ (w.x b) p)

/-- Jacobian perturbation in physical variables. -/
def Z (b : Bool) (p : AsymptoticVector3) : AsymptoticMatrix3 :=
  (k.J w b p - k.A b p) * k.B b p

def adj (b : Bool) (p : AsymptoticVector3) : AsymptoticMatrix3 :=
  (1 + k.Z w b p).adjugate - 1

/-- One-form in the nominal placement. -/
def m (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  (k.B b p)ᵀ *ᵥ w.N b p

def source (v : Bool → AsymptoticVector3 → AsymptoticVector3)
    (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  k.m w b p + (k.adj w b p - (k.Z w b p)ᵀ) *ᵥ v b p

/-- Contraction step to find velocity via the nominal Leray operator. -/
def step (v : Bool → AsymptoticVector3 → AsymptoticVector3)
    (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  k.P (k.source w v) b p - k.adj w b p *ᵥ v b p

def iter (n : ℕ) := (k.step w)^[n] 0

/-- The fluid velocity at parcel positions, evaluated in label variables. -/
def velocity (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  limUnder atTop (fun n : ℕ => k.iter w n b p)

/-- Pulling back by the nominal chart to determine parcel motion. -/
def drive (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  k.B b (w.X b p) *ᵥ k.velocity w b p

variable (F : Force)

def pushW (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  k.h⁻¹ • (k.J w b p *ᵥ F.W b p)

def den (b : Bool) (p : AsymptoticVector3) : 𝓡 :=
  (k.pushW w F b p) ⬝ᵥ (k.pushW w F b p) + F.d b p ^ 2

/-- Direction of the pushed-forward string tangent (modified for global definition). -/
def dir (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  (csqrt (k.den w F b p))⁻¹ • k.pushW w F b p

/-- Curvature forcing on the covector variable, before weight. -/
def stress (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  (k.J w b p)ᵀ *ᵥ dirDerivWithin univ (F.W b p) (k.dir w F b) p

/-- Right-hand side in the parcel evaluation (before clock factor). -/
def rhs (e : EvalParams) : State := fun b p =>
  k.gate • (e.χ p • k.drive w b p, F.a b p • k.stress w F b p)

/-- Denominator before parcel displacement. -/
def baseDen (k : Scene) (b : Bool) (p v : AsymptoticVector3) (d : 𝓡) : 𝓡 :=
  let a := k.h⁻¹ • (k.A b p *ᵥ v)
  a ⬝ᵥ a + d ^ 2

end Scene

/-! ## Physical charts -/

/-- The two label tubes are separately and jointly embedded,
modulo longitudinal periodicity. -/
structure Chart (Y : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg (b) : Regular (Y b)
  periodic (b) : Function.Periodic (Y b) (asymptoticUnitVec 2)
  inj {b b' p p'} : p ∈ tube (9/10) → p' ∈ tube (9/10) →
    Y b p = Y b' p' → b = b' ∧ ∃ i ∈ cInt, p' = p + i • asymptoticUnitVec 2
  det (b) {p} : p ∈ tube (9/10) → (jacobianWithin univ (Y b) p).det ≠ 0

namespace Chart

variable (Y : Bool → AsymptoticVector3 → AsymptoticVector3)

/-- Physical region corresponding to a pair of label tubes. -/
def image (s : 𝓡) := ⋃ b, Y b '' tube s

/-- Convey to physical space the values of a label function in the
tubes, elsewhere zero. -/
def push {E : Type} [Zero E] (f : Bool → AsymptoticVector3 → E) (x : AsymptoticVector3) : E := by
  classical
  exact if h : ∃ b, ∃ p ∈ tube (17/20), Y b p = x then
    f h.choose h.choose_spec.choose else 0

/-- Transported covector field. -/
def impulse (N : Bool → AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → AsymptoticVector3 :=
  push Y (fun b p => ((jacobianWithin univ (Y b) p)⁻¹)ᵀ *ᵥ N b p)

/-- Velocity with material one-form N in this placement. -/
def velocity (N : Bool → AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → AsymptoticVector3 := NearlyInternal.cLeray (impulse Y N)

/-- Positions of parcels, given their placement in the reference labels. -/
def motion (w : State) (b : Bool) (p : AsymptoticVector3) := Y b (w.X b p)

end Chart

namespace Scene

/-- The scene channels come from the indicated physical chart. -/
structure Realizes (e : EvalParams) (k : Scene)
    (Y : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop where
  chart : Chart Y
  bound (b) {p} : p ∈ tube (17/20) → ‖Y b p‖ ≤ e.L
  jac (b) {p} : p ∈ tube (17/20) → k.A b p = jacobianWithin univ (Y b) p
  inv (b) {p} : p ∈ tube (17/20) → k.B b p = (jacobianWithin univ (Y b) p)⁻¹
  gate : k.gate = 1
  project {f M} (hf : Source e f M) {g : AsymptoticVector3 → AsymptoticVector3} (hg : Regular g)
      (hs : Function.support g ⊆ Chart.image Y (3/4))
      (he : ∀ b, ∀ p ∈ tube (17/20), g (Y b p) = f b p)
      (b) {p} (hp : p ∈ tube (17/20)) :
    k.P f b p = NearlyInternal.cLeray g (Y b p)

/-- Realization up to a common orthogonal transformation and translation. -/
def FitsChart (e : EvalParams) (k : Scene)
    (Y : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop :=
  Chart Y ∧ ∃ Y' Q c, k.Realizes e Y' ∧ Qᵀ * Q = (1 : AsymptoticMatrix3) ∧
    ∀ b, ∀ p ∈ tube (9/10), Y b p = Q *ᵥ (Y' b p) + c

def Physical (e : EvalParams) (k : Scene) : Prop :=
  ∃ Y, k.Realizes e Y

namespace FitsChart

variable {e : EvalParams} {k : Scene} {Y : Bool → AsymptoticVector3 → AsymptoticVector3}

lemma physical (h : FitsChart e k Y) : Physical e k := by
  obtain ⟨_, Y', _, _, hy, _⟩ := h
  exact ⟨_, hy⟩

lemma gate (h : FitsChart e k Y) : k.gate = 1 :=
  let ⟨_, hy⟩ := h.physical
  hy.gate

end FitsChart

end Scene

/-! ## Tape and solver -/

/-- Unit event interval plus a collar (also evolve forwards and
backwards locally at junctions). -/
def collar : Set 𝓡 := thicken 1 (Icc 0 1)

theorem collar_sub {t : 𝓡} (ht : t ∈ collar) : 1 - t ∈ collar := by
  obtain ⟨s, ⟨hs, hs'⟩, h⟩ := ht
  refine ⟨1 - s, ⟨sub_nonneg.mpr hs', sub_le_self _ hs⟩, ?_⟩
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact h

/-- Scale factor in the tiny-time regime (for schedule actions). -/
def EvalParams.clock (e : EvalParams) : 𝓡 := cpowN (Real.log (e.R⁻¹ ^ 6))

namespace EvalParams

variable (e : EvalParams)

lemma L_pos : 0 < e.L := zero_lt_one.trans e.one_lt

lemma L_le_R : e.L ≤ e.R :=
  (le_self_pow₀ e.one_lt.le (by decide : (32 : ℕ) ≠ 0)).trans e.large

lemma R_gt : 1 < e.R := e.one_lt.trans_le e.L_le_R

lemma R_pos : 0 < e.R := zero_lt_one.trans e.R_gt

lemma radius_pos (big : Bool) : 0 < e.radius big := by
  cases big
  · exact pow_pos (inv_pos.mpr e.R_pos) _
  · exact pow_pos e.L_pos _

lemma norm_clock : ‖e.clock‖ = e.R⁻¹ ^ 6 := by
  rw [clock, norm_cpowN, Real.exp_log (pow_pos (inv_pos.mpr e.R_pos) _)]

lemma clock_ne : e.clock ≠ 0 :=
  norm_pos_iff.mp (e.norm_clock.symm ▸ pow_pos (inv_pos.mpr e.R_pos) _)

lemma tiny_clock {u : 𝓡} (hu : ‖u‖ ≤ 1) : ‖e.clock * u‖ ≤ e.R⁻¹ ^ 6 := by
  rw [norm_mul, ← e.norm_clock]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

lemma Linv_pos : 0 < e.L⁻¹ := inv_pos.mpr e.L_pos

lemma Linv_lt : e.L⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ e.one_lt

end EvalParams

/-- Time variable, including the event index. -/
abbrev Slot := Hyper ℕ × 𝓡

/-- A program of finitely (hyper-) many events, each with a duration factor (gain)
and varying scene. -/
structure Tape where
  n : Hyper ℕ
  scene : Slot → Scene
  gain : Hyper ℕ → 𝓡

namespace Tape

def slots (T : Tape) : Set Slot :=
  Iio T.n ×ˢ collar

/-- Extended by a terminal slot (there the second coordinate is immaterial). -/
def times (T : Tape) : Set Slot :=
  Iic T.n ×ˢ collar

structure OK (e : EvalParams) (T : Tape) : Prop where
  small : T.n.Small
  scene {q} : q ∈ T.slots → (T.scene q).OK e
  ni_scene : Scene.NIFam e T.scene T.slots
  ni_gain : NearlyInternalOn T.gain (Iio T.n)
  bound {i} : i < T.n → ‖T.gain i‖ ≤ 1

structure NIFam (e : EvalParams) (T : ι → Tape) (s : Set ι) : Prop where
  n : NearlyInternalOn (fun j => (T j).n) s
  scene : Scene.NIFam e (fun p : ι × Slot => (T p.1).scene p.2)
    {p | p.1 ∈ s ∧ p.2 ∈ (T p.1).slots}
  gain : NearlyInternalOn (fun p : ι × Hyper ℕ => (T p.1).gain p.2)
    {p | p.1 ∈ s ∧ p.2 < (T p.1).n}

structure Plot (e : EvalParams) (T : 𝓡 → Tape) : Prop where
  n {z} : ‖z‖ < 1 → (T z).n = (T 0).n
  scene {q} : q ∈ (T 0).slots → Scene.Plot e (fun z => (T z).scene q)
  gain {i} : i < (T 0).n → Disc (fun z => (T z).gain i)

def Physical (e : EvalParams) (T : Tape) : Prop :=
  ∀ q ∈ T.slots, (T.scene q).Physical e

/-- Setup: physical scenes and small curl required only if working
at larger clocks. -/
structure Run (e : EvalParams) (big : Bool) (T : Tape)
    (F : Force) (w : State) (u : 𝓡) : Prop where
  tape : T.OK e
  physical : big = true → T.Physical e
  force : F.OK e
  init : w.Good e big
  clock : ‖u‖ ≤ e.radius big

section

open scoped Asymptotic.Hyper

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Contribution of previous slots plus current slot (if any). -/
def sumAt (n : Hyper ℕ) (f : Slot → Y) (q : Slot) : Y :=
  q.1.range.sum (fun i => intervalIntegral 0 1 (fun s => f (i, s))) +
    if q.1 < n then intervalIntegral 0 q.2 (fun s => f (q.1, s)) else 0

-- Seal the implementation for defeq performance.
private opaque summation :
    {g : Hyper ℕ → (Slot → Y) → Slot → Y // g = sumAt} := ⟨_, rfl⟩

/-- Integral from the beginning of the tape (defined by `sumAt`). -/
@[no_expose] def integral (T : Tape) : (Slot → Y) → Slot → Y := summation.val T.n

lemma integral_def (T : Tape) : T.integral (Y := Y) = sumAt T.n :=
  congrFun summation.property T.n

end

/-- Tape integral of state-valued data, computed pointwise. -/
def rise (T : Tape) (f : Slot → State) (q : Slot) : State := fun b p =>
  T.integral (fun x => f x b p) q

/-- Right-hand side for the state path. -/
def slope (T : Tape) (e : EvalParams) (F : Force) (u : 𝓡)
    (f : Slot → State) (q : Slot) : State :=
  (u * T.gain q.1) • (T.scene q).rhs (f q) F e

variable (T : Tape) (e : EvalParams) (F : Force) (w : State) (u : 𝓡)

/-- Picard iteration step. -/
def step (f : Slot → State) (q : Slot) : State :=
  w + T.rise (T.slope e F u f) q

def iter (n : ℕ) : Slot → State :=
  (T.step e F w u)^[n] 0

/-- Trajectory via Picard iteration. Use under assumptions of `Run`. -/
def solve (q : Slot) : State := fun b p =>
  limUnder atTop (fun n => T.iter e F w u n q b p)

def finish : State := T.solve e F w u (T.n, 0)

end Tape

/-! ## Readers and schedule actions -/

/-- Scene dynamics for each alphabet letter and each point in the collared unit interval. -/
structure Reader (α : Type) where
  allowed : Hyper α → Prop
  scene : Hyper α → 𝓡 → Scene

namespace Reader

variable {α : Type}

structure OK (e : EvalParams) (r : Reader α) : Prop where
  ok {a} : r.allowed a → ∀ t ∈ collar, (r.scene a t).OK e
  ni : Scene.NIFam e (Function.uncurry r.scene) ({a | r.allowed a} ×ˢ collar)

/-- NI test on a family of readers. -/
def NIFam (e : EvalParams) (r : ι → Reader α) (s : Set ι) : Prop :=
  Scene.NIFam e (fun p : ι × Hyper α × 𝓡 => (r p.1).scene p.2.1 p.2.2)
    {p | p.1 ∈ s ∧ (r p.1).allowed p.2.1 ∧ p.2.2 ∈ collar}

structure Safe (e : EvalParams) (big : Bool) (r : Reader α) : Prop where
  ok : r.OK e
  physical : big = true → ∀ {a}, r.allowed a → ∀ t ∈ collar, (r.scene a t).Physical e

abbrev Fits (r : Reader α) := Excursion.ScheduleFits r.allowed

/-- Reverse time when reading a negative copy of an event. -/
def evtTime (v : Excursion.Event α) (t : 𝓡) : 𝓡 := by
  classical
  exact if v.dur < 0 then 1 - t else t

theorem evtTime_mem (v : Excursion.Event α) {t} (ht : t ∈ collar) : evtTime v t ∈ collar := by
  unfold evtTime
  split
  · exact collar_sub ht
  · exact ht

variable [Inhabited α]

/-- Interpret a schedule by a program of scenes. -/
def tape (r : Reader α) (w : Excursion.Schedule α) : Tape where
  n := w.length
  scene q := r.scene (w.get q.1).atom (evtTime (w.get q.1) q.2)
  gain i := (w.get i).dur.col

/-! ## Observation coordinates -/

inductive Part where
  | x
  | n

structure Test where
  room : Bool
  point : AsymptoticVector3
  part : Part
  i : Fin 3

def Test.eval (j : Test) (w : State) : 𝓡 :=
  match j.part with
  | .x => w.x j.room j.point j.i
  | .n => w.N j.room j.point j.i

/-- Tests vanishing on planar states. -/
def Test.off (j : Test) : Prop :=
  match j.part with
  | .x => j.i = 2
  | .n => j.i ≠ 2

/-- Observations resolved by order in the tension parameter:
zero, first variation (tangent), higher (after subtracting both). -/
inductive TestDisk where
  | zero (j : Test)
  | tangent (j : Test)
  | high (j : Test) (z : 𝓡) (hz : ‖z‖ < 1)

/-- Distinguished low orders (in particular, the would-be non-planar tangent). -/
def TestDisk.bad : TestDisk → Prop
  | .zero _ => True
  | .tangent j => j.off
  | .high .. => False

def TestDisk.eval (k : TestDisk) (w : 𝓡 → State) : 𝓡 :=
  match k with
  | .zero j => j.eval (w 0)
  | .tangent j => deriv (fun z => j.eval (w z)) 0
  | .high j z _ =>
    j.eval (w z) - j.eval (w 0) - z * deriv (fun z => j.eval (w z)) 0

def normalizer (e : EvalParams) : 𝓡 :=
  cpowN (Real.log e.R⁻¹)

/-- Small-clock action on states (material data fixed). -/
def action (r : Reader α) (e : EvalParams) (F : Force) : Excursion.Action α State Test where
  allowed := r.allowed
  dom := State.OK e
  obs j x := normalizer e * j.eval x
  sig w u x := (r.tape w).finish e F x (e.clock * u)

/-- The same action with states and material data depending analytically
on a separate disc parameter, with order zero and first variation distinguished. -/
def diskAction (r : Reader α) (e : EvalParams) (F : 𝓡 → Force) :
    Excursion.Action α (𝓡 → State) TestDisk where
  allowed := r.allowed
  dom := State.Disk e
  obs j x := normalizer e * j.eval x
  sig w u x z := (r.tape w).finish e (F z) (x z) (e.clock * u)

end Reader
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
