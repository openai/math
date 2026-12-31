module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Grid
public import OAI.MathematicalPhysics.NewtonianGravity.GPredDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CalDefs

/-!
# Specification of decoding from the observation bus (§CI)

`Readout` says a binned measurement recovers, with high power precision
and low computation rate, the labeled data `CF` of masses, relative
exterior states and normalized spin. This is at normalized base points
with geometry; it has **no** requirement to avoid boundaries.

Also: gravitational observation from measurements before binning (including
exact injectivity with power loss).

-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CI
open Filter NC
open scoped FastCore

variable {D : Dim} {ι : Type}

section
variable (k : Knobs) (C : Ctx ι)

/-- Observation bus, from a family of measurements in normalized coordinates. -/
def bus (obs : D.Sensor → NGerm D C.l ℝ) (i : ι) (p : D.NB) : ℕ :=
  Bus.encode (k.binDepth (C.n i))
    (fun j : Fin D.sensorCount => (obs (D.sensor j)).rep i p)

/-- Reading at true coupling, with labels available and geometry.
Here `K` will be a compact of good centers (q=0). -/
structure Admissible (K : Set D.NB) (B : ℝ) (i : ι) (p : D.NB)
    (o : D.Order) : Prop where
  q : p.q = k.qPhys (C.n i)
  mem : ((0, p.data), p.spin) ∈ K
  geometry : p.data.Geometry B (scaleL (C.n i) ^ (-1.1 * k.η)) o

/-- Uniform decoding property of an observation system, over each
environment and geometry constant, at the indicated rate and precision.
The inputs are: original context operand, bus and labels. These suffice
to predict the raw CF data. -/
def Readout (nb : ι → NBScale D) (obs : D.Sensor → NGerm D C.l ℝ) : Prop :=
  ∀ (K : Set D.NB), IsCompact K → K ⊆ D.nbDom → ∀ (B : ℝ), 1 ≤ B →
  ∀ (e : Extension C) (p : e.β → D.NB) (o : e.β → D.Order),
    (∀ᶠ a in e.l, Admissible k C K B (e.i a) (p a) (o a)) →
    Runs .nc e.T (fun a => bus k C obs (e.i a) (p a)) → Runs .nc e.T o →
    Approx (.rate k.req) e.T k.PM (fun a => (nb (e.i a)).cf (p a))
end

/-- Observation-decoding problem with auxiliary function (used to estimate
the rotation rate from internal parameters). -/
structure Problem (D : Dim) (k : Knobs) (C : Ctx ι) where
  nb : ι → NBScale D
  obs : D.Sensor → NGerm D C.l ℝ
  aux : NGerm D C.l ℝ

abbrev Readings (D : Dim) := D.Sensor → ℝ

namespace Problem
variable {k : Knobs} {C : Ctx ι} (P : Problem D k C)

/-- Prediction budgets for decoder input. -/
structure Pred : Prop where
  nb : NBScale.Precise C P.nb
  obs : ∀ a, GPred C (k.lo 23000) (k.hi 23000) (P.obs a)
  aux : GPred C (k.lo 23000) (k.hi 23000) P.aux

abbrev Readout := CI.Readout k C P.nb P.obs

def readings (i : ι) (p : D.NB) : Readings D := fun a => (P.obs a).rep i p

/-- On admissible sets with given labels, readings (before binning) determine
the normalized data (including offsets); fixed power loss depending only
on dimension. And a rate algorithm (under predictor assumptions `Pred`)
recovers both those data and their raw counterparts, up to requested power
precision u given readings to precision u + const. Input for this claim:
as in `Readout`, but supply the approximate readings in place of the bus. -/
structure Observation (K : Set D.NB) (B : ℝ) : Prop where
  separates : ∀ᶠ i in C.l, ∀ (o : D.Order) (p p' : D.NB),
    Admissible k C K B i p o → Admissible k C K B i p' o →
    dist p.data p'.data ≤ scaleL (C.n i) ^ ((D.maxMoment : ℝ) + 6) *
      dist (P.readings i p) (P.readings i p')
  recover : P.Pred → ∀ u ∈ Set.Ioc 0 k.PM,
    ∀ (e : Extension C) (p : e.β → D.NB) (o : e.β → D.Order) (y : e.β → Readings D),
      (∀ᶠ a in e.l, Admissible k C K B (e.i a) (p a) (o a) ∧
        dist (y a) (P.readings (e.i a) (p a)) ≤
          scaleL (e.T.n a) ^ (-(u + D.maxMoment + 7))) →
      RunsR .nc e.T y → Runs .nc e.T o →
      Approx (.rate k.req) e.T u
        (fun a => ((p a).data, (P.nb (e.i a)).cf (p a)))

end Problem

/-!
## Observation-decoding interface (§§CH–CI)

Input: a pure base drift Hamiltonian, calibrated in the sense of the
harmonic estimates; one translation coefficient per axis, with
comparison term close to a well-conditioned linear function of
internal parameters.

What is measured: the array in `Dim.measure`, i.e. a simple mixing of
the translation coefficients and the drift derivatives of the first.

Conclusions: good variation of every measurement in the spin direction
(relevant for reading the bits by physical execution), and decoding
the data from binned measurements.
-/

open Asymptotics

section
variable {l : Filter ι} (M : Cal.Model D l)
  (drift : NGerm D l ℝ) (f : Axis D.d → NGerm D l ℝ)

/-- Allowed tick count (which the decoder need not know). -/
def Count (n : ι → ℝ) : Prop :=
  (∀ᶠ i in l, 1 ≤ n i) ∧ n =O[l] M.w 0.00001

/-- Analytic and calibration assumptions. -/
def Input : Prop :=
  (∃ n, Count M n ∧ M.Calibrated 1 (AGerm.const n⁻¹ * drift)) ∧
  (∃ n, Count M n ∧ ∀ a, M.Unitless (-0.0013)
    (AGerm.const n⁻¹ * f a - NB.lift D (M.probe a)))

/-- Sensor germs. -/
def observations : D.Sensor → NGerm D l ℝ :=
  D.measure f (fun g => M.tensor.pb g drift)
end

def problem (k : Knobs) (C : Ctx ι) (M : Cal.Model D C.l)
    (drift : NGerm D C.l ℝ) (f : Axis D.d → NGerm D C.l ℝ) : Problem D k C where
  nb := M.nb
  obs := observations M drift f
  aux := M.valid.scInv * drift

structure Ready {k : Knobs} {C : Ctx ι} (M : Cal.Model D C.l)
    (P : Problem D k C) : Prop where
  unitless : ∀ a, M.Unitless (-0.0009) (P.obs a)
  slope : ∀ a, ObsSlope C.l P.nb (fun i => k.qPhys (C.n i)) (P.obs a).rep
  observe : ∀ K, IsCompact K → K ⊆ D.nbDom → ∀ B, 1 ≤ B → P.Observation K B
  readout : P.Pred → P.Readout

def Works (D : Dim) (k : Knobs) : Prop :=
  ∀ ⦃ι : Type⦄ (C : Ctx ι) (M : Cal.Model D C.l)
    (drift : NGerm D C.l ℝ) (f : Axis D.d → NGerm D C.l ℝ),
    Tendsto C.n C.l atTop →
    (∀ i, M.X i = k.X (C.n i)) →
    (∀ᶠ i in C.l, (M.nb i).dq * k.qPhys (C.n i) = (scaleL (C.n i))⁻¹) →
    Input M drift f → Ready M (problem k C M drift f)

def Contract : Prop :=
  ∀ D : Dim, ∀ᶠ k in hierarchy, Works D k

/-!
## Polar filtering and raw estimates for decoding

The signal polynomial of §CI.2. We do **not** normalize by the coefficient
of a harmonic in the measurement. Instead observe that the coefficient
(after differentiation) is an unknown function of the internal parameters
only (with bounds to rule out vanishing). Thus a second measurement on
*dummy* exterior data can calibrate this factor.

`Problem.Raw` gives unnormalized estimates:
* Vector measurement linearizing the internal parameters.
* For exact internal parameters, the yaw of the comparison propagation
  can be computed by a scalar differentiation on the zero-coupling slice.
* The measurement filtered using **any approximate yaw** recovers exterior
  moment derivatives up to the unknown (invertible) factors.

See `CI/Main` for the deduction of computational decoding.
-/

/-- Extract the vector for internal calibration. -/
def vector : Readings D →L[ℝ] D.Z :=
  ContinuousLinearMap.pi (fun a =>
    if a = D.firstAxis then ContinuousLinearMap.proj (.inl a)
    else ContinuousLinearMap.proj (.inl a) - ContinuousLinearMap.proj (.inl D.firstAxis))

/-- Sequence of directional derivatives (starting at order one). -/
def signal (y : Readings D) (r : ℕ) : ℂ :=
  if h : r < D.rmax then y (.inr ⟨r, h⟩) - (y (.inl D.firstAxis) : ℂ) else 0

/-! ### Filtering polynomial -/

/-- Shift minus scalar multiple. -/
def shift {R : Type*} [Mul R] [Sub R] (w : R) (s : ℕ → R) (r : ℕ) : R :=
  s (r + 1) - w * s r

def project {R : Type*} [Mul R] [Sub R] (w : ℤ → R) (modes : List ℤ)
    (s : ℕ → R) : ℕ → R :=
  modes.foldl (fun t b => shift (w b) t) s

def target (m ℓ : ℕ) : ℕ := m + 2 + ℓ

/-- Emit one filter root per mode and possible order below T. -/
def levels : ℕ → List ℤ
  | 0 => []
  | t + 1 =>
    levels t ++ if 3 ≤ t then (Finset.Ioo (-(t : ℤ)) t).toList else []

/-- Filter roots. Omit one occurrence of `m`: we want to reject other modes
through order `target - 1`, but retain that mode at this order after subtracting
its yaw frequency ℓ times, to resolve the slow motion of the sites.
Omit also one zero, since the signal starts at the first derivative. -/
def polar (m ℓ : ℕ) : List ℤ :=
  ((levels (target m ℓ)).erase (m : ℤ)).erase 0

/-- Extract a moment derivative, up to scaling.
`d` is an approximation of the yaw. -/
def filtered (m ℓ : ℕ) (d : ℝ) (y : Readings D) : ℂ :=
  project (fun a => Complex.I * a * d) (polar m ℓ) (signal y) 0

/-! ### Problem with raw estimates -/

abbrev Dummy (D : Dim) := Prony.Scene D.p D.d

/-- A fixed spinor used throughout the decoding computations. -/
def atData (q : ℝ) (v : D.CF) : D.NB :=
  ((q, v), Spinor.one D.d)

namespace Problem
variable {C : Ctx ι} {k : Knobs} (P : Problem D k C)

/-- Reading function on normalized data. -/
def Y (i : ι) (v : D.CF) : Readings D :=
  fun b => (P.obs b).rep i (atData (k.qPhys (C.n i)) v)

/-- Comparison vector function, evaluated on dummy data at zero coupling. -/
def vector₀ (s : Dummy D) (i : ι) (a : Alpha) : D.Z :=
  vector (fun b => (P.obs b).rep i (atData 0 (a, s)))

/-- Comparison yaw function, evaluated on dummy data at zero coupling. -/
def delta (s : Dummy D) (i : ι) (a : Alpha) : ℝ :=
  fderiv ℝ (P.aux.rep i) (atData 0 (a, s)) ((0, (1, 0), 0), 0) / (P.nb i).ell

structure Calibration (s : Dummy D) (W : ι → Alpha →L[ℝ] D.Z) : Prop where
  upper : ∀ᶠ i in C.l, ‖W i‖ ≤ 1
  lower : ∀ᶠ i in C.l, ∀ a, ‖a‖ ≤ k.X (C.n i) ^ (0.00103 : ℝ) * ‖W i a‖
  linearize : LocEst C.l Set.univ (fun i => k.X (C.n i) ^ (-0.00128 : ℝ))
    (fun i a => P.vector₀ s i a - W i a)
  vector : LocEst C.l D.dataDom (fun i => scaleL (C.n i) ^ (-2.9 : ℝ))
    (fun i v => vector (P.Y i v) - P.vector₀ s i v.1)
  delta : LocEst C.l Set.univ 1 (P.delta s)

structure PolarEstimate (s : Dummy D) (m ℓ : ℕ) (c : ι → Alpha → ℂ) : Prop where
  coeff : LocEst C.l Set.univ (fun i => scaleL (C.n i) ^ (0.01 : ℝ)) c
  nz : ∀ᶠ x in (ADom.local C.l Set.univ).filter, c x.1 x.2 ≠ 0
  inv : LocEst C.l Set.univ (fun i => scaleL (C.n i) ^ (0.01 : ℝ))
    (fun i a => (c i a)⁻¹)
  signal : LocEst C.l (D.dataDom ×ˢ Set.univ)
    (fun i => scaleL (C.n i) ^ (-0.9 : ℝ)) (fun i x =>
      let v := x.1
      let d := P.delta s i v.1 + (scaleL (C.n i) ^ (2 : ℕ))⁻¹ * x.2
      scaleL (C.n i) ^ (m + 1 + ℓ) • filtered m ℓ d (P.Y i v) -
        c i v.1 * v.scene.readout m ℓ)

structure Raw : Prop where
  big : Tendsto C.n C.l atTop
  valid : NBScale.Valid P.nb C.l
  ell : ∀ᶠ i in C.l, (P.nb i).ell⁻¹ ≤ scaleL (C.n i)
  obs : ∀ a, GEst 1 (P.obs a)
  aux : GEst (fun i => scaleL (C.n i)) P.aux
  calibration (s : Dummy D) (hs : s.Mem) :
    ∃ W, P.Calibration s W
  polar (s : Dummy D) (hs : s.Mem)
      (m ℓ : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ D.maxMoment) (hℓ : ℓ ≤ 2)
      (hdepth : m + ℓ ≤ D.maxMoment + 1) :
    ∃ c, P.PolarEstimate s m ℓ c

end Problem

end OAI.MathematicalPhysics.NewtonianGravity.Three.CI
