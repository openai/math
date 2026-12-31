module

public import OAI.MathematicalPhysics.NavierStokes.Restart.IV.Age.Clock.ExistenceInterval
public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
public import OAI.Analysis.IncompressibleFlow.Vorticity.History
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped ContDiff Topology

namespace PressureFeedback.LocalControl

/-- An interval budget: a finite cover whose sum of lengths is bounded. -/
def Brief (Z : Set ℝ) (budget : ℝ) : Prop :=
  ∃ (q : ℕ) (a b : Fin q → ℝ),
    (∀ i, a i ≤ b i) ∧
    Z ⊆ (⋃ i, Icc (a i) (b i)) ∧
    ∑ i, (b i - a i) ≤ budget

lemma Brief.mono {X Y : Set ℝ} {A B : ℝ} (h : Brief X A) (hs : Y ⊆ X) (hle : A ≤ B) :
    Brief Y B := by
  obtain ⟨q, a, b, hab, hx, he⟩ := h
  exact ⟨q, a, b, hab, hs.trans hx, he.trans hle⟩

end PressureFeedback.LocalControl

namespace PressureFeedback.Experiment

open scoped FastNormed FastVector FastRealJet

/-! ## Chamber and readings -/

/-- Velocity or vorticity field on three-space. -/
abbrev VF := R3 → R3

/-- A disturbance consists of the two incident coefficient lists. -/
abbrev Input (d : ℕ) := VJet d × VJet d

/-- Fields specifying a chamber and observation geometry. Parent units. -/
structure Bench (d : ℕ) where
  /-- Scale ratio. -/
  n : ℝ
  /-- Initial time. -/
  t₀ : ℝ
  /-- Chamber sidelength. -/
  L : ℝ
  /-- Viscosity. -/
  ν : ℝ
  /-- Normalization radius in both systems. -/
  R : ℝ
  /-- Child origin. -/
  o : ℝ → R3
  /-- Gauge point. -/
  p : ℝ → R3
  /-- Aperture ratio (observation radius / R, child units). -/
  r : ℝ
  /-- Undisturbed incident. -/
  H : ℝ → VF
  /-- Extend incident coefficients. -/
  extend : ℝ → Input d →ₗ[ℝ] VF
  /-- Reference initial vorticity. -/
  omega : VF
  /-- Pulse set. -/
  Z : Set ℝ

namespace Bench

variable {d : ℕ} (B : Bench d)

/-- Final time `(1 - n⁻²)⁻¹`, in both clocks. -/
def E := IV.Age.Clock.last B.n

/-- Full time interval. -/
def times := Icc B.t₀ B.E

/-- Parent-time observation interval. -/
def obs := Icc 1 B.E

/-- Parent time `1 + n⁻²s` as a function of child time `s`. -/
def down := IV.Age.Clock.dn B.n

/-- Incident from parent (regular velocity field). -/
def regular (h : VJet d) (x : R3) : R3 :=
  h.eval (B.R⁻¹ • x)

/-- Incident from child (exterior velocity field). -/
def exterior (j : VJet d) (t : ℝ) (x : R3) : R3 :=
  j.outer ((B.n / B.R) • (x - B.o t))

/-- Transfer of the direct regular field into child units.
Translate regular harmonic coefficients and rescale velocity, space. -/
def transfer (t : ℝ) (h : VJet d) : VJet d :=
  B.n⁻¹ • VJet.scale B.n⁻¹ (VJet.translate (B.R⁻¹ • B.o t) h)

/-- Inner aperture radius in parent units. -/
def aperture : ℝ := B.r * B.R / B.n

/-- Region for the vortex layer at observation times. -/
def layer (t : ℝ) : Set R3 :=
  {x | ‖x‖ < B.R / 2 ∧ 4 * B.aperture < dist x (B.o t)}

/-- Inner reading operator on velocities. If `center`, replace regular
degrees zero and one by central readings. -/
def innerRead (center : Bool) (t : ℝ) (v : VF) : VJet d :=
  VJet.scale B.r⁻¹
    (VJet.read d center (fun x => B.n⁻¹ • v (B.o t + B.aperture • x)))

/-- Outer reading operator on velocities. -/
def outerRead (v : VF) : VJet d :=
  VJet.readOut d (fun x => v (B.R • x))

/-- Readings of the self-induced velocity (inner, child time). -/
def inside (center : Bool) (w : ℝ → VF) (s : ℝ) : VJet d :=
  B.innerRead center (B.down s) (biotSavart B.L (w (B.down s)))

/-- Readings of the self-induced velocity (outer, parent time). -/
def outside (w : ℝ → VF) (t : ℝ) : VJet d :=
  B.outerRead (biotSavart B.L (w t))

/-- Total incident, including the disturbance prescribed by `g`. -/
def incoming (g : ℝ → Input d) (t : ℝ) : VF :=
  B.H t + B.extend t (g t)

/-- Selected vorticity evolution, certified by `Success`. -/
def run (w₀ : VF) (g : ℝ → Input d) : ℝ → VF :=
  chamber B.L (fun _ => B.ν) (B.incoming g) 0 B.t₀ w₀

/-- Reference vorticity evolution. -/
def baseline := B.run B.omega 0

/-! ### Data and solutions -/

/-- Smooth solenoidal zero-average seed. -/
def Seed (v : VF) : Prop :=
  SpatiallyPeriodic ∞ B.L v ∧ coordDivergence v = 0 ∧ perAvg B.L v = 0

/-- Chamber solution. Write the Duhamel formula in two-form
notation: `-lieTwo v w = curl (v × w)` for divergence-free vorticity
`w`. The heat operators are periodic-solution heat operators
realized on covering space. -/
structure Solves (w₀ : VF) (h w : ℝ → VF) (I : Set ℝ) : Prop where
  initial : w B.t₀ = w₀
  cx : CxPer 2 B.L w I
  sol : ∀ t ∈ I, coordDivergence (w t) = 0
  mild : MildVorticityEquation (fun _ => B.ν) (induced B.L h w) 0 w I

/-- Solution up to E; also recording prefix uniqueness (hence
causality) and also fourth order regularity whenever the reference
data have it. -/
structure Success (w₀ : VF) (g : ℝ → Input d) : Prop
    extends B.Solves w₀ (B.incoming g) (B.run w₀ g) B.times where
  input : MeasPer 2 B.L (B.incoming g) B.times
  avg : ∀ t ∈ B.times, perAvg B.L (B.run w₀ g t) = perAvg B.L w₀
  unique : ∀ t ∈ B.times, ∀ h' w',
    B.incoming g =ᵐ[volume.restrict (Icc B.t₀ t)] h' →
    B.Solves w₀ h' w' (Icc B.t₀ t) →
    EqOn (B.run w₀ g) w' (Icc B.t₀ t)
  fourth : SpatiallyPeriodic 4 B.L B.omega → MeasPer 4 B.L B.H B.times →
    MeasPer 4 B.L (B.incoming g) B.times ∧ CxPer 4 B.L (B.run w₀ g) B.times

/-! ### Setup for both experiments -/

/-- Pulse intervals of total parent duration `≤ ε`. -/
def Pulses (ε : ℝ) := LocalControl.Brief B.Z ε

/-- Negligible vorticity off the layer. -/
def Leak (w : ℝ → VF) (ε : ℝ) : Prop :=
  ∀ t ∈ B.obs, ∀ x ∈ perBox B.L \ B.layer t, ‖w t x‖ ≤ ε

/-- Geometry bounds using an old power `M` (fixed before choosing accuracy). -/
structure Size (M : ℝ) : Prop where
  n_ge : 2 ≤ B.n
  early : B.t₀ < 1
  visc : 0 < B.ν
  radius : 0 < B.R
  box : B.L ∈ Icc (16 * B.R) M
  o_cont : ContinuousOn B.o B.obs
  o_size : ∀ t ∈ B.obs, ‖B.o t‖ ≤ B.R / 4
  p_cont : ContinuousOn B.p B.obs
  p_size : ∀ t ∈ B.obs, ‖B.p t‖ ≤ B.R / 4
  aperture : B.r ∈ Icc M⁻¹ (1 / 16)

/-- Experimental setup, with undisturbed data and extension operators.
Disturbances agree with their prescribed fields on the layer at observation
times; in the aperture one sees just the disturbance from the parent. -/
structure Setup (M : ℝ) : Prop extends B.Size M where
  field_smooth : ∀ t ∈ B.times, ContDiff ℝ ∞ (B.H t)
  ext_smooth : ∀ t ∈ B.times, ∀ g, ContDiff ℝ ∞ (B.extend t g)
  field : MeasPer 4 B.L B.H B.times
  sol : ∀ t ∈ B.times, ∀ x, coordDivergence (B.H t) x = 0
  layer : ∀ t ∈ B.obs, IsPotentialOn (B.H t) (B.layer t)
  seed : B.Seed B.omega
  ext : ∀ g, MeasPer 4 B.L (fun t => B.extend t g) B.times
  ext_sol : ∀ t ∈ B.times, ∀ g x, coordDivergence (B.extend t g) x = 0
  ext_size : ∀ t ∈ B.times, ∀ g, bcNorm 4 (B.extend t g) ≤ M * ‖g‖
  ext_layer : ∀ t ∈ B.obs, ∀ g, ∀ x ∈ B.layer t,
    B.extend t g x = B.regular g.1 x + B.exterior g.2 t x
  ext_ball : ∀ t ∈ B.obs, ∀ g, ∀ x ∈ Metric.closedBall (B.o t) B.aperture,
    B.extend t g x = B.regular g.1 x

/-- Allowed disturbances in transmission (of unit size). -/
structure Admissible (g : ℝ → Input d) : Prop where
  measurable : AEStronglyMeasurable g volume
  bounded : ∀ t, ‖g t‖ ≤ 1
  zero : ∀ t < 1, g t = 0
  gauge : ∀ t ∈ B.obs, B.regular (g t).1 (B.p t) = 0

/-- Direct field transferred from regular component of a disturbance,
in child time. Does not include the disturbance from the child. -/
def direct (g : ℝ → Input d) (s : ℝ) :=
  B.transfer (B.down s) (g (B.down s)).1

/-- For `d ≤ D`: restrict to degrees through `d`, extending the input lists by zero. -/
def restrict {D : ℕ} (B : Bench D) (d : ℕ) : Bench d :=
  { B with
    extend := fun t => (B.extend t).comp ((VJet.cut D).prodMap (VJet.cut D)).toLinearMap }

end Bench

/-! ## Cancellation and transmission -/

variable {d : ℕ}

/-- Every (child time) subinterval integral has norm at most `ε`. -/
def Primitive (E : ℝ) (b : ℝ → VJet d) (ε : ℝ) : Prop :=
  IntervalIntegrable b volume 0 E ∧
  ∀ s ∈ Icc 0 E, ∀ u ∈ Icc s E, ‖∫ t in s..u, b t‖ ≤ ε

/-- Smooth target in child time, compactly supported in (0,1). -/
def Signal (b : ℝ → VJet d) : Prop :=
  ContDiff ℝ ∞ b ∧ tsupport b ⊆ Ioo 0 1

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Conclusion for the first experiment in a fixed chamber, with
signal space represented by a linear map `β` from a finite dimensional
normed space `F` (think of `β` as inclusion and `z : F` as the signal).
Here `f` is the map launching signals, `r` is a common amplitude radius
and `ε = n ^ (-b)`. Also recording vorticity localization including for
the perturbation, and the small duration-times-height cost of the pulses via
a bound `P` valid inside and outside. -/
structure Transmits (B : Bench d) (M ε : ℝ) (β : F →ₗ[ℝ] ℝ → VJet d)
    (f : F →ₗ[ℝ] VF) (r : ℝ) : Prop where
  seed : ∀ z, B.Seed (f z)
  pos : 0 < r
  start : B.Success B.omega 0
  leak : B.Leak B.baseline ε
  send : ∃ P : ℝ, 1 ≤ P ∧ B.Pulses (ε / B.n ^ 2 / P) ∧
    ∀ z, ‖z‖ ≤ 1 → ∀ g, B.Admissible g → ∀ α : ℝ, |α| ≤ r →
    let w₀ := B.omega + α • f z
    let w := B.run w₀ (α • g)
    let δout := B.outside w - B.outside B.baseline
    B.Success w₀ (α • g) ∧ B.Leak (w - B.baseline) (ε * |α|) ∧
    (∀ center,
      let δin := B.inside center w - B.inside center B.baseline
      (∀ s ∈ Icc 0 B.E, ‖δin s‖ ≤ P * |α|) ∧
      Primitive B.E (α • B.direct g + δin - α • β z) (ε * |α|)) ∧
    (∀ t ∈ B.obs, ‖δout t‖ ≤ P * |α|) ∧
    ∀ t ∈ B.obs \ B.Z, ‖δout t‖ ≤ M * |α| ∧
      (z = 0 → (∀ v, (g v).1 = 0) →
        ‖δout t‖ ≤ |α| * (M * (∫ v in (1 : ℝ)..t, ‖(g v).2‖) + ε))

/-! ## Exact local control -/

abbrev OpenUnit := Ioo (0 : ℝ) 1

/-- Test measures have one real signed component per coefficient.
Intrinsically they are vector measures with values in the dual. -/
abbrev Test (d : ℕ) :=
  VectorMeasure OpenUnit (VJet d →L[ℝ] ℝ)

def Test.variation (μ : Test d) : Measure OpenUnit :=
  VectorMeasure.variation (V := VJet d →L[ℝ] ℝ) μ

def Test.Finite (μ : Test d) : Prop :=
  IsFiniteMeasure μ.variation

/-- Reading against a test. The history `f` is used just on (0,1). -/
def reading (μ : Test d) (f : ℝ → VJet d) : ℝ :=
  ∫ᵛ s, f s ∂[ContinuousLinearMap.apply ℝ _; μ]

variable {m : ℕ}

/-- Target space for the control problem with `m` tests. -/
abbrev Values (m : ℕ) := Fin m → ℝ

/-- Bounded measurable disturbances, with sup norm. -/
abbrev Noise (d : ℕ) := MeasHist (Input d)

/-- Vector of test readings varying noise and launch coordinates. -/
def Bench.probe (B : Bench d) (μ : Fin m → Test d)
    (f : Values m →ₗ[ℝ] VF) (center : Bool) (p : Noise d × Values m) : Values m :=
  fun i => reading (μ i) (B.inside center (B.run (B.omega + f p.2) p.1))

/-- Conclusion for the second experiment in a fixed chamber.
Change readings by `a` using launch coordinates `y a`. The
`m`-dimensional affine space is parameterized by the injective chart
`z ↦ B.omega + f z`; smooth choice of data means locally smooth in
these coordinates as a function of the target vector. Same chart for
both sets of readings. -/
structure ExactControl (B : Bench d) (μ : Fin m → Test d)
    (f : Values m →ₗ[ℝ] VF) : Prop where
  injective : Function.Injective f
  seed : ∀ z, B.Seed (f z)
  control : ∀ center, ∃ y : Values m → Values m, y 0 = 0 ∧
    ∀ᶠ a in 𝓝 0,
      let w₀ := B.omega + f (y a)
      ContDiffAt ℝ ∞ y a ∧ B.Success w₀ 0 ∧
      ∀ i, reading (μ i) (B.inside center (B.run w₀ 0)) =
        reading (μ i) (B.inside center B.baseline) + a i
  -- Also record transversality, useful to correct for known disturbances.
  smooth : ∀ center, ∀ᶠ p in 𝓝 0,
    ContDiffAt ℝ ∞ (B.probe μ f center) p ∧ B.Success (B.omega + f p.2) p.1
  transverse : ∀ center, ‖fderiv ℝ (fun z => B.probe μ f center (0, z)) 0 - 1‖ < 1 / 2

/-! ## Joint statement -/

/-- Change the reference vorticity and incident field. -/
def Bench.around (B : Bench d) (v : VF) (W : ℝ → VF) : Bench d :=
  { B with omega := v, H := W }

/-- Neighborhood and data conditions for new references. No solenoidality
of the incident is needed (if no longer solenoidal, still solve the
vorticity equation). -/
structure Bench.Local (B : Bench d) (δ : ℝ) (v : VF) (W : ℝ → VF) : Prop where
  valid : SpatiallyPeriodic 2 B.L v
  sol : coordDivergence v = 0
  valid_field : MeasPer 2 B.L W B.times
  initial : bcNorm 2 (v - B.omega) ≤ δ
  field : ∀ t ∈ B.times, bcNorm 2 (W t - B.H t) ≤ δ

/-- Simultaneous performance, also robust to small changes of reference
(with geometry, signal inputs, launch maps and common radius fixed;
measuring changes of readings from the **new** reference). -/
def Bench.Performs (B : Bench d) (M ε : ℝ) (β : F →ₗ[ℝ] ℝ → VJet d)
    (μ : Fin m → Test d) : Prop :=
  B.Setup M ∧
    ∃ f r e, Transmits B M ε β f r ∧ ExactControl B μ e ∧
      ∃ δ > 0, ∀ v W, B.Local δ v W →
        Transmits (B.around v W) M ε β f r ∧ ExactControl (B.around v W) μ e

/-- There is an old power exponent `A`. Then fix finite degrees
through `d`, any accuracy, any finite-dimensional signal space, and any
number (possibly zero) of independent finite test measures. We can choose
a viscosity exponent `K` and radius exponent `δ`. For each sufficiently
large integer scale ratio, both experiments succeed in one chamber.
-/
def ExperimentResults : Prop :=
  ∃ A : ℝ, 0 < A ∧
  ∀ (d : ℕ) (b : ℝ), 0 < b →
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (β : F →ₗ[ℝ] ℝ → VJet d), (∀ z, Signal (β z)) →
  ∀ (m : ℕ) (μ : Fin m → Test d),
    (∀ i, (μ i).Finite) → LinearIndependent ℝ μ →
  ∃ K δ : ℝ, 0 < K ∧ δ ∈ Ioo 0 1 ∧
    ∀ᶠ n : ℕ in atTop, ∃ B : Bench d,
      B.n = n ∧ B.ν = B.n ^ (-2 * K) ∧ B.R = B.n ^ δ ∧
      B.Performs (B.n ^ A) (B.n ^ (-b)) β μ

/-!
## Corollary: correction for a known disturbance

In any chamber from the experiments, use either the central or the fitted
readings for the low degrees, this time including the incoming field in
the observed velocity (so one cannot assume a continuous integrand in
time). Use time tests that are densities of bounded variation.
-/

/-- Incidents modulo a.e. equality, with essential sup norm. -/
abbrev NoiseClass (d : ℕ) : Type := MeasureTheory.Lp (Input d) ⊤ (volume : Measure ℝ)

/-- Bounded representative of the same size. -/
def NoiseClass.Lift (c : NoiseClass d) (g : Noise d) : Prop :=
  c =ᵐ[volume] g ∧ ‖g‖ ≤ ‖c‖

abbrev Weight (d : ℕ) := ℝ → (VJet d →L[ℝ] ℝ)

def Weight.BV (η : Weight d) : Prop := BoundedVariationOn η (Icc (0 : ℝ) 1)

def window (η : Weight d) (v : ℝ → VJet d) : ℝ := ∫ s in (0 : ℝ)..1, η s (v s)

/-- The measure has density `η` (only need the formula on continuous tests). -/
def Weight.Represents (η : Weight d) (μ : Test d) : Prop :=
  ∀ v, ContinuousOn v (Icc (0 : ℝ) 1) → reading μ v = window η v

namespace Bench
variable (B : Bench d)

/-- Readings of the **total** velocity, in child time. -/
def total (center : Bool) (v : VF) (g : Noise d) (s : ℝ) : VJet d :=
  let t := B.down s
  B.innerRead center t (induced B.L (B.incoming g) (B.run v g) t)

/-- Given small disturbances `c` in `L∞` and targets `a`, a unique small
correction `y(c, a)` in chart `e` achieves the requested change in time
averages. Smooth in disturbances and targets.

To run the experiment use any bounded representative of the same
size. If such a representative satisfies gauge and timing, the
quantitative estimate also holds. -/
def Correction (C ε : ℝ) (η : Fin m → Weight d) (e : Values m →ₗ[ℝ] VF) : Prop :=
  ∀ center, ∃ r > 0, ∃ y : NoiseClass d × Values m → Values m, y 0 = 0 ∧
    ∀ᶠ p : NoiseClass d × Values m in 𝓝 0,
      let c := p.1
      let a := p.2
      ContDiffAt ℝ ∞ y p ∧
      ‖y p‖ < r ∧
      (∃ g, c.Lift g) ∧
      ∀ g, c.Lift g →
        (B.Admissible g → ‖y p‖ ≤ C * (‖a‖ + ε * ‖c‖)) ∧
        ∀ z, ‖z‖ < r →
          let v := B.omega + e z
          let new := B.total center v g
          let old := B.total center B.omega 0
          B.Success v g ∧
          (∀ i, IntervalIntegrable (fun s => η i s (new s)) volume 0 1) ∧
          (z = y p ↔ ∀ i, window (η i) new = window (η i) old + a i)

end Bench

/-- Combine the two experiments. The additional hypotheses on `B` are
just from the setup, even in the openness statement perturbing the
reference (since they do not involve the reference). The constant
doesn't depend on the chamber. -/
def KnownDisturbance : Prop :=
  ∀ {d m : ℕ} {η : Fin m → Weight d}, (∀ i, (η i).BV) →
  ∃ C : ℝ, 0 < C ∧
    ∀ {B : Bench d} {M ε : ℝ}, 0 ≤ ε →
    B.Size M →
    (∀ t ∈ B.obs, ∀ g, ∀ x ∈ Metric.closedBall (B.o t) B.aperture,
      B.extend t g x = B.regular g.1 x) →
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {β : F →ₗ[ℝ] ℝ → VJet d} {f r}, Transmits B M ε β f r →
    ∀ {μ : Fin m → Test d} {e}, ExactControl B μ e →
    (∀ i, (η i).Represents (μ i)) →
      B.Correction C ε η e

/-! ## Auxiliary for pulse scheduling -/

/-- Pulse envelope with a small excess area against a prescribed measure. -/
structure Envelope (σ : Measure OpenUnit) (κ : ℝ → ℝ) : Prop where
  ge : ∀ s, 1 ≤ κ s
  integrable : Integrable (fun s : OpenUnit => κ s) σ
  integral : (∫ s : OpenUnit, κ s ∂σ) ≤ 1 + σ.real univ

end PressureFeedback.Experiment

end

end OAI.MathematicalPhysics.NavierStokes
