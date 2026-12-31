module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTKMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Portal

/-!
# Tidal waves

On cells at a regular center (ADS isynth, tidal probe and pole splitting).

`PulseGood` specifies the price regime. We write `x` for a radiation input,
`u` for the cell scale, `q` for its time center. `oscPacket` does the
installation with unit pulse scaling. `wavePacket` is an explicit free
metric in a gauge chosen to make localization transparent; `stressH`
gives the quadratic Einstein source. We want two observables:
* central precession (pole); `pp` is a simple integral for this;
* electric curvature and its covariant Hessian at the center (tide);
  `Waterline` abstracts the response formula needed of such a quantity.

These are on the *quadratic* scale, and concern the interaction of a packet
with its conjugate. They add over independent phases. To evaluate the
angular velocity one also includes the screw term.

`flatSpin` and `flatTide` are leading approximations. `waveFlat` is given
in Cartesian coordinates of the blowup, `(t-q, 2 y) / u` for `y` the spatial
disk coordinate. Damping costs us little, reduces axial and conical
integrals to cell scale, and lets us pass to Fourier formulas without
needing distribution-valued transforms.

Here we isolate the kernel API, independently of station configurations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix
open Collar (put tail V4 M4 z)
open FG (Disk)

section
variable [Zoom]

/-! ## Normalizations -/

/-- A pulse is given in the broad chart of a cell.

`u` is the time scale; `U` its price. `p` bounds smaller costs, such as
annular prices on the input. `rflip` reflects the constituent chart with
the convention of `inst`. -/
structure PulseGood (U p : ℝ) (u : K) (x : Rad) : Prop where
  pos : 0 < p
  gap : 10^30 * p ≤ U
  u_pos : 0 < u
  scale : ExactPrice U u
  rad : RadBand p x
  inv : rflip x = x
  price : Price (-p) x

/-- Rescale the electric spectrum at the center on the pulse scale. -/
def shrinkSpectrum (u : K) (a : Spectrum) : Spectrum :=
  (u^3 • a.1, u^5 • a.2)

def little (U : ℝ) : K := mon (0.0001 * U)
def Rmax (U : ℝ) : K := mon (-0.0002 * U)
def Tmax (U : ℝ) : K := mon (-0.0004 * U)

/-- Fractional gain on pulse scaling. -/
def eGain : ℝ := 0.00000001

/-! ## Flat waves -/

/-- Covector of the plane wave. -/
def flatCov (v : Sp) : V4 K :=
  (1/2 : K) • (Hyp.η4 *ᵥ nullVec (asSpin v))

/-- Metric wave amplitude as a function of spinor and helicity weights. -/
def flatAmp (v : Sp) (b : Hel) : M4 KC :=
  let E := pol (asSpin v)
  (8 * erg v ^ 2)⁻¹ • Collar.block 0 0 0 (b 0 • E + b 1 • E.map (starRingEnd KC))

/-- Positive wave, spatial TT metric. -/
def waveFlat (x : Rad) : Disk K KC := fun y =>
  ∫ᶻ v, KC.phase (flatCov v ⬝ᵥ y) • flatAmp v (x v)

/-- Conjugation without transpose. -/
def waveBar (h : Disk K KC) : Disk K KC :=
  fun y => (h y).map (starRingEnd KC)

/-- Quadratic Ricci source from opposite frequencies, i.e. the neutral part of
`-½ d²Ric` of the real free wave. -/
def flatSource (x : Rad) : Disk K K :=
  let h := waveFlat x
  fun y => -(WAction.d2N 1 (fun _ => Hyp.η4) h (waveBar h) y).map KC.re

/-! ## Damped kernels -/

/-- Double curl, with sign corresponding to wave operator ∂ₜ² − Δ. -/
def ribbon (H : Disk K K) (y : V4 K) : M3 K :=
  let F := EE.Spot.ddm H y
  Matrix.of fun a b =>
    F a.succ 0 0 b.succ + F 0 b.succ a.succ 0 - F 0 0 a.succ b.succ - F a.succ b.succ 0 0

def flatLoad (H : Disk K K) (y : V4 K) : Spectrum :=
  (ribbon H y, fun i j => EE.Spot.ddm (ribbon H) y i.succ j.succ)

/-- Damped electric spectrum at scaled time `T`. -/
def flatTide (U : ℝ) (x : Rad) (T : K) : Spectrum :=
  let f := flatLoad (flatSource x)
  ∫ᶻ R in 0..Rmax U, (R * K.exp (-little U * R) / 2) •
    ∫ᶻ n, f (put (T-R) (R • n.val)) + f (put (T+R) (R • n.val)) ∂kProb2

/-- Damped central precession kernel. -/
def flatSpin (U : ℝ) (x : Rad) : V3 K :=
  ∫ᶻ R in 0..Rmax U, ((1 + little U * R) * K.exp (-little U * R) / K.pi) •
    ∫ᶻ n, (∫ᶻ T in (-Tmax U)..(Tmax U),
      cross3 n.val (tail (flatSource x (put T (R • n.val)) 0))) ∂kProb2

/-! ## Wave packet

Use a temporal primitive of the Cartan flux, patched only near the wall
for normalizability. The temporal primitive has especially good estimates
because temporal frequencies on the gauge-invariant Weyl data are high.
-/

def oscPacket (q u : K) (x : Rad) : WallOsc :=
  K.sqrt u • inst q u x

def frameWave (a : WallOsc) (y : V4 K) : R4 KC :=
  let C := kGraviton a
  let r := KESU.unstereo y
  both KC.I (C r) (TT.kFlip C r)

/-- Time primitive on mean-free periodic two-forms, contracted with ∂ₜ. -/
def timePrim (F : V4 K → Form2 KC) (y : V4 K) : Form1 KC :=
  ∫ᶻ s in 0..(2*K.pi), (s / (2*K.pi)) • F (y + put s 0) 0

/-- Displacement from wall in an O(u)-collar; zero outside a slightly
larger collar. -/
def patchDelta (u : K) (y : V4 K) : V4 K :=
  let v := tail y
  let f := v ⬝ᵥ v - 1
  let b := 1 + f * K.smoothTransition (2 - (f / u)^2)
  put 0 ((1 - (K.sqrt b)⁻¹) • v)

def patchPotential (u : K) (a : V4 K → Form1 KC) (y : V4 K) : Hyp.M5 KC :=
  let v := patchDelta u y
  ∫ᶻ s in (0 : K)..1, eval1 (a (y - s • v)) v

def gaugeWave (u : K) (A : V4 K → Form2 KC) : V4 K → Form1 KC :=
  timePrim A - d0 (patchPotential u (timePrim A))

/-- Positive free metric packet. -/
def wavePacket (q u : K) (x : Rad) : Disk K KC :=
  letI : Cal.Circle K := ⟨K.cos, K.sin⟩
  seed (gaugeWave u (flux 0 (frameWave (oscPacket q u x))))

/-! ## Neutral second-order source

For `dB(h₂) = z⁴ H`. The quadratic source uses a wave and its
complex conjugate. -/

def breath (h : Disk K KC) : Disk K K :=
  fun y => -(WAction.d2B z (FG.base KC) h (waveBar h) y).map KC.re

def stressH (q u : K) (x : Rad) : Disk K K :=
  FG.stripM 4 (breath (wavePacket q u x))

/-! ## Pole observable

Integrate `z³ H` against a first-harmonic rotation, with covector
components and radial coordinate both in disk coordinates.
-/

def poleH (H : Disk K K) : V3 K :=
  ∫ᶻ r in (0 : K)..1,
    ∫ᶻ n, (∫ᶻ t in -K.pi..K.pi,
      let y := put t (r • n.val)
      (z y ^ 3 / (2*K.pi)) • cross3 n.val (tail (H y 0))) ∂kProb2

/-- Packet's contribution to central precession. -/
def pp (u : K) (x : Rad) : V3 K :=
  poleH (stressH 0 u x)

/-! ## Comparing with flat waves -/

/-- Specification for the tidal packet contribution. -/
structure Waterline where
  tide (q u : K) (x : Rad) (t : K) : Spectrum
  near : ∀ {U p u x}, PulseGood U p u x →
    ∀ (q : K) {T : K}, Price (-p) T →
      Price (eGain * U)
        (shrinkSpectrum u (tide q u x (q + u*T)) - flatTide U x T)
  far : ∀ {U p u x}, PulseGood U p u x →
    ∀ {q t : K}, Low p (K.sin (t - q)) →
      Price (-(10^20*p)) (tide q u x t)
  lifts : ∀ {X R : Type} [Reps X R]
    {S : Set X} {q u t : X → K} {x : X → Rad}
    {p cap : ℝ},
    (∀ a ∈ S, ∃ U ≤ cap, PulseGood U p (u a) (x a)) →
    LiftsOn q S → LiftsOn u S →
    LiftsOn (fun v : X × Sp => x v.1 v.2) {v | v.1 ∈ S} →
    LiftsOn t S →
      LiftsOn (fun a => tide (q a) (u a) (x a) (t a)) S

end

class PulseLaw : Prop where
  pp_price : ∀ [Zoom] {U p u x}, PulseGood U p u x →
    Price (-U - 10^20*p) (pp u x)
  pp_flat : ∀ [Zoom] {U p u x}, PulseGood U p u x →
    Price (eGain * U) (u • pp u x - flatSpin U x)
  pp_rot_phase : ∀ [Zoom] {U p u x}, PulseGood U p u x → ∀ r θ,
    pp u (KC.phase θ • rspin r x) = KS3.rotate r *ᵥ pp u x
  pp_lifts : ∀ [Zoom] {X R : Type} [Reps X R]
    {S : Set X} {u : X → K} {x : X → Rad}
    {p cap : ℝ},
    (∀ a ∈ S, ∃ U ≤ cap, PulseGood U p (u a) (x a)) →
    LiftsOn u S →
    LiftsOn (fun v : X × Sp => x v.1 v.2) {v | v.1 ∈ S} →
      LiftsOn (fun a => pp (u a) (x a)) S
  pp_arc : ∀ [Zoom] {U p : ℝ} {u : K → K} {x : K → Rad},
    (∀ a ∈ delta, PulseGood U p (u a) (x a)) →
    Arc u →
    (∀ a ∈ delta, High (10^20*p) (u a / u 0 - 1)) →
    (∀ v, Arc (fun a => x a v)) →
      Arc (fun a => pp (u a) (x a))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
