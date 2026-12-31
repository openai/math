module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Reel.PrincipalReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolGlass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Chant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFMixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapTrap

/-!
# Ordinary membrane: principal stationary solution and its responses

Reflecting proof, ADS §hcell. Here the ordinary membranes may be in the
horizontal regime or experiencing rotation. We construct a solution
of the principal equations throughout the tube `Reel.Reach`.

The proof uses the same two reductions as in the manuscript:

1. At given occupations and frequencies, take the transverse binding
   solution. See `Hart`. Widths use the current frequencies, not their
   means.
2. Solve the longitudinal equations on the resulting branch. Here an
   explicit rearrangement is helpful. If `h` is the mass-gradient
   rate (without the detuning term), and `d` the width correction,
   stationarity requires constant `f h` and constant `(m/f) (h+d)`.
   Thus frequency is proportional to `1/h`, occupation proportional
   to `1/(h*(h+d))`. This works also for a passive frequency.

Here are definitions and the contract `Stages`. In particular:

* `Modulation`: relative mass and frequency modulations on each species.
* `Reel.pair`, `Reel.U`: pairing and transverse state.
* `Reel.finite`: finite-interaction contribution to the rate.
* `Reel.roll`: stationary modulation.
* `Reel.seat`: principal seat (with stationary base).

The leading solve itself needs only the field along the body equator.
Thus we also give conclusions for general longitude inputs (`Canvas`);
these allow precise estimates on modulation and its variations and
will be used to handle the cusp.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

set_option genSizeOf false
set_option genInjectivity false

open Hart Pack

variable [Request] [Design] [Block]

/-- Modulation of masses (first coordinate) and frequencies (second),
relative to their prescribed means. -/
abbrev Modulation := Species → K → K × K

structure Modulation.Valid (x : Modulation) : Prop where
  mass (i) : Slow (fun ψ => (x i ψ).1)
  freq (i) : Slow (fun ψ => (x i ψ).2)
  size (i ψ) : Cart.size (x i ψ) ≤ tol^2
  mean (i) : integralZ circleZ (x i) = 0

def Modulation.shift (x : Modulation) (t : K) : Modulation :=
  fun i ψ => x i (ψ+t)

/-- Input field on the equator. We use units relative to total energy.
Some uses require only longitude regularity, with the physical sphere
playing no role. -/
structure Canvas (V : K → K) : Prop where
  ribbon : Ribbon (1-a₀) V
  half (ψ) : V (ψ + K.pi) = V ψ
  size (ψ) : V ψ ≲ₖ[haze] 1

variable [Selection]

namespace Reel

variable (p : Reel)

/-! ## Transverse state and rates -/

/-- Ruling portion of target total energy. -/
def part (i : Species) := (1 + i.σ * p.j) / 2

/-- Species portion of target total energy. -/
def piece (i : Species) := p.part i * Selection.frac p.z i

def pair (x : Modulation) : Pairing where
  R := 1
  f i ψ := p.freq i * (1 + (x i ψ).2)
  m i ψ := Selection.frac p.z i * (1 + (x i ψ).1)

/-- Local occupancy relative to total energy, summed over both helicities. -/
def strip (x : Modulation) (i : Species) (ψ : K) : K :=
  p.piece i * (1 + (x i ψ).1)

variable [Limit] [Hart.Theory]

/-- Transverse state at a modulation. -/
def U (x : Modulation) : States :=
  Hart.Theory.branch false (p.pair x)

/-- Same-side complement: species on the ruling opposite `i`. -/
def acrossFrom (i : Species) := (active false).filter (·.side ≠ i.side)

/-- Scalar trap rate (optionally differentiated in widths).
The source wave arguments are ket then bra. -/
def core (x : Modulation) (i : Species) (ψ : K)
    (u v : States) (d : List TrapD) : K :=
  ∑ j ∈ acrossFrom i, ∫ᶻ t,
    let a := (p.pair x).width
    let target := p.U x i ψ
    ((1-K.cos t) * p.strip x j (ψ-t)) *
      (kip2 target
        (logTrapβ d (a i ψ) (a j (ψ-t)) (i.σ * t/2)
          (u j (ψ-t)) (v j (ψ-t)) target)).re
    ∂circleZ

/-- Interaction rate with the opposite-ruling large logarithm removed,
normalized by target energy. Same-ruling flat classical contribution
is just the negative hit. -/
def finite (x : Modulation) (i : Species) (ψ : K) : K :=
  (∑ j ∈ acrossFrom i, hitLog 0 (p.strip x j) ψ) - 1 -
    (∑ j ∈ active false, thruDelay (p.strip x j) ψ) -
    p.core x i ψ (p.U x) (p.U x) []

/-- Width correction (from log-frequency differentiation). -/
def d (x : Modulation) (i : Species) (ψ : K) : K :=
  p.core x i ψ (p.U x) (p.U x) [.s] / 2

variable (V : K → K)

/-- Virial level normalized by target energy and centered at half
the large logarithm. -/
def offset (x : Modulation) : K :=
  1/2 - p.j^2 * p.Λ / 2 +
    ∑ i ∈ active false, ∫ᶻ ψ,
      p.strip x i ψ * (V ψ + p.finite x i ψ) ∂circleZ

def h (x : Modulation) (i : Species) (ψ : K) :=
  -i.σ * p.k + (V ψ + p.finite x i ψ - p.offset V x)

/-- Divide by mean. -/
def normalize (f : K → K) : K → K :=
  fun ψ => f ψ / integralZ circleZ f

def update (x : Modulation) : Modulation :=
  fun i ψ =>
    let f := fun θ => (p.h V x i θ)⁻¹
    let m := fun θ => f θ / (p.h V x i θ + p.d x i θ)
    (normalize m ψ - 1, normalize f ψ - 1)

/-- Stationary modulation. -/
def roll : Modulation :=
  Classical.epsilon fun x => x.Valid ∧ p.update V x = x

/-! ## Principal seat -/

variable [Loom]

def base : Vars where
  m := p.wire 0 (fun i _ ψ => p.mass i / 2 * (1 + (p.roll V i ψ).1))
  f := p.wire 0 (fun i _ => (p.pair (p.roll V)).f i)
  u := p.wire 0 (fun i _ => p.U (p.roll V) i)
  nu := p.wire 0 (fun i => p.σ * p.h V (p.roll V) i 0 * (p.pair (p.roll V)).f i 0)
  b := p.σ * (p.Λ/2 + p.offset V (p.roll V))
  geo := 0
  harm := 0

def flag := p.wire 0 Species.σ

def wind : Word := p.wire 0 (fun i => i.σ * p.freq i / p.ell^2)

/-- Read equatorial input in normalized units. -/
def light (W : KS2 → K) : K → K :=
  fun ψ => W (KS2.longitude ψ 0) / p.σ

def seat (W : KS2 → K) (frm : KS3) (χ : Word) : Seat where
  ell := p.ell
  frm := frm
  flag := p.flag
  τ := 0
  β := p.wire 1 Species.σ
  sign := p.wire 1 Species.parity
  w := p.spin
  W := W
  χ := χ
  base := p.base (p.light W)

/-! ## Geometry and parameter families -/

def inclination : ℝ := (valZ p.size).toReal

def height : ℝ := -(valZ p.k).toReal

/-- Price meter. In particular `D` corresponds to error size
`ell × max(1,|k| size)`. -/
def meter : Meter :=
  let D := min p.r (p.r - p.height + p.inclination)
  { primary := false
    r := p.r
    sat := p.sat
    k := p.height
    D := D
    L := min D (p.r + p.inclination - (1-a₀)) }

/-- Field hypotheses at an ordinary seat, on the given parameters. -/
structure Cloth (W : KS2 → K) : Prop where
  light : Canvas (p.light W)
  lip (x y) : p.light W x - p.light W y ≲ₖ[haze] p.size * (x-y)
  even : EvenZ p.r W
  edge : p.meter.Edge W
  rim (ψ) {δ z : K} : Price 0.8 δ → Price 0.8 z →
    Price 0.5 (W (KS2.longitude (ψ+δ) z) - W (KS2.longitude ψ 0))

/-- Joint families for the solution capsule. -/
structure Thread {P R : Type} [Reps P R] (p : P → Reel) (W : P → KS2 → K)
    (S : Set P) : Prop where
  reel : LiftsOn p S
  field : LiftsOn (Function.uncurry W) (S ×ˢ Set.univ)
  reach : ∀ x ∈ S, (p x).Reach
  cloth : ∀ x ∈ S, (p x).Cloth (W x)

/-- Parameter arcs on the natural modulation scales. -/
structure Sweep (n : ℕ) (p : K → Reel) : Prop where
  reach : ∀ t ∈ delta, (p t).Reach
  ell : ∀ t ∈ delta, (p t).ell = (p 0).ell
  ts : ∀ t ∈ delta, (p t).ts = (p 0).ts
  j : Fog haze n (K.sqrt (p 0).Λ)⁻¹ (fun t => (p t).j)
  w : Fog haze n (p 0).k (fun t => (p t).w)
  s : Fog haze n (p 0).size (fun t => (p t).s)
  c : Fog haze n 1 (fun t => (p t).c)
  σ : Fog haze n 1 (fun t => (p t).σ)
  z : Fog haze n 1 (fun t => (p t).z)

/-- Parameter arcs including fields; on the equatorial band require
analyticity, not just on the equator. -/
structure Loop (p : K → Reel) (W : K → KS2 → K) : Prop extends Sweep 0 p where
  cloth : ∀ t ∈ delta, (p t).Cloth (W t)
  band (ψ) {z} : Price ((p 0).r - 4*a₁) z →
    Arc (fun t => W t (KS2.longitude ψ z))

/-! ## Longitudinal conclusions -/

structure Rates (x : Modulation) : Prop where
  allowed : Allowed Selection.params false (p.pair x)
  finite (i) : Slow (p.finite x i)
  d (i) : Slow (p.d x i)
  finite_bound (i ψ) : p.finite x i ψ ≲ₖ[haze] 1
  d_bound (i ψ) : p.d x i ψ ≲ₖ[haze] 1
  finite_shift (t i ψ) : p.finite (x.shift t) i ψ = p.finite x i (ψ+t)
  d_shift (t i ψ) : p.d (x.shift t) i ψ = p.d x i (ψ+t)
  U_shift (t i ψ) : p.U (x.shift t) i ψ = p.U x i (ψ+t)

structure RatesJoint {P R : Type} [Reps P R] (p : P → Reel) (x : P → Modulation)
    (S : Set P) : Prop where
  finite (i) : LiftsOn (fun s : P × K => (p s.1).finite (x s.1) i s.2) (S ×ˢ Set.univ)
  d (i) : LiftsOn (fun s : P × K => (p s.1).d (x s.1) i s.2) (S ×ˢ Set.univ)
  U (i) : LiftsOn (fun s : P × K × Y => (p s.1).U (x s.1) i s.2.1 s.2.2) (S ×ˢ Set.univ)

structure RatesFog (n : ℕ) (p : K → Reel) (x : K → Modulation) : Prop where
  finite (i ψ) : Fog haze n 1 (fun t => (p t).finite (x t) i ψ)
  d (i ψ) : Fog haze n 1 (fun t => (p t).d (x t) i ψ)
  U (i ψ) : FogCap haze n 1 (fun t => (p t).U (x t) i ψ)

/-- First-order modulation multiplied by the signed large parameter. -/
def screen (i : Species) (ψ : K) : K × K :=
  let x := i.σ * (V ψ - integralZ circleZ V)
  (2*x, x)

structure RollOK : Prop where
  valid : (p.roll V).Valid
  update : p.update V (p.roll V) = p.roll V
  unique {x : Modulation} : x.Valid → p.update V x = x → x = p.roll V
  shift (t : K) : p.roll (fun ψ => V (ψ+t)) = (p.roll V).shift t
  flat : (∀ x y, V x = V y) → p.roll V = 0

structure RollFog (n : ℕ) (p : K → Reel) (V : K → K → K) : Prop where
  roll (i ψ) : Fog haze n (p 0).k⁻¹ (fun t => (p t).roll (V t) i ψ)
  sub (i ψ) : Fog haze n (p 0).k⁻¹ (fun t =>
    (p t).k • ((p t).roll (V t) i ψ) - screen (V t) i ψ)
  finite (i ψ) : Fog haze n (p 0).k⁻¹ (fun t =>
    (p t).finite ((p t).roll (V t)) i ψ - (p t).finite 0 i ψ)
  d (i ψ) : Fog haze n (p 0).k⁻¹ (fun t =>
    (p t).d ((p t).roll (V t)) i ψ - (p t).d 0 i ψ)
  U (i ψ) : FogCap haze n (p 0).k⁻¹ (fun t =>
    (p t).U ((p t).roll (V t)) i ψ - (p t).U 0 i ψ)
  offset : Fog haze n 1 (fun t => (p t).offset (V t) ((p t).roll (V t)))

/-! ## At actual seats -/

/-- Angular bandwidth parameter for some responses, still enjoying
a gain compared with the ordinary packet width. -/
def mar : ℝ := 1 - 0.9 * a₀

/-- Bandwidth at one color. -/
structure BandOK (x : Vars) (i : Clr) (p q : ℝ) : Prop where
  m (j) : Ribbon p (x.m i j)
  f (j) : Ribbon p (x.f i j)
  u (j) : Web p q q (x.u i j)

/-- Sharp bounds, in particular on longitude variation. -/
structure Calm (x : Vars) (i : Clr) (M L F : K) : Prop where
  m (j ψ) : x.m i j ψ ≲ₖ[haze] M
  f (j ψ) : x.f i j ψ ≲ₖ[haze] M * F
  u (j ψ) : SchwartzCap haze M (x.u i j ψ)
  m_sub (j ψ ψ') : x.m i j ψ - x.m i j ψ' ≲ₖ[haze] L * (ψ-ψ')
  f_sub (j ψ ψ') : x.f i j ψ - x.f i j ψ' ≲ₖ[haze] L * (ψ-ψ') * F
  u_sub (j ψ ψ') : SchwartzCap haze (L * (ψ-ψ')) (x.u i j ψ - x.u i j ψ')

def meanFreq : Word := p.wire 0 p.freq

structure BaseOK : Prop where
  freq (i j) : integralZ circleZ ((p.base V).f i j) = p.meanFreq i
  energy : (p.base V).energy = p.wire 0 p.mass
  mass : ∑ i ∈ Finset.univ.erase 0, (p.base V).energy i = p.σ
  balance : ∑ i ∈ Finset.univ.erase 0, p.flag i * (p.base V).energy i = p.σ * p.j
  half : (p.base V).turn K.pi = p.base V
  flat : (∀ x y, V x = V y) → (p.base V).Rest
  flip : {p with s := -p.s}.base V = p.base V
  band (i) : BandOK (p.base V) i (1-a₀) 0

structure BaseFog (n : ℕ) (p : K → Reel) (V : K → K → K) : Prop where
  level : Fog haze n 1 (fun t => ((p t).base (V t)).b - (p t).σ * (p t).Λ / 2)
  mass (ψ) : Fog haze n (p 0).k⁻¹ (fun t =>
    (∑ i ∈ Finset.univ.erase 0, ∑ j, ((p t).base (V t)).m i j ψ) - (p t).σ)

/-! ## Tilt response -/

/-- Reference odd wave variation at uniform longitude.
As usual the pairing masses in the Hartree solver are normalized
per ruling, not globally. -/
def tipped : States :=
  (Hart.Theory.trans false (p.pair 0) ((p.pair 0).oddForce (p.U 0)) 0).1

structure Tip (y : Vars) : Prop where
  m : y.m = 0
  f : y.f = 0
  harm : y.harm = 0
  bound (i : Species) : i ∈ active false → ∀ ψ,
    LowTame (p.tipped i ψ)
  error (i : Species) : i ∈ active false → ∀ j ψ,
    SchwartzCap haze (p.ell * p.w * p.s * (|p.j| + |p.k|⁻¹))
      (y.u (col i) j ψ - (2*p.ell*p.w*p.s) • p.tipped i ψ)

/-! ## Probe readings -/

def reed : Piper.Reed where
  freq := p.meanFreq
  factor _ := p.σ • arr4 1 1 1.5 1.5
  D i := K.sqrt (p.meanFreq i)
  u := p.wire 0 (fun i => p.U 0 i 0)
  M := Hart.Theory.size

/-- Thresholds can be taken independent of cell parameters. -/
def table (i : Clr) : K :=
  if i = 6 then 0 else
    if i = 0 then Hart.Theory.size^40 * K.sqrt (rounded .narrow)
    else K.sqrt (rounded (shade i)) / Hart.Theory.size^20

/-- Uniform transverse forcing for an even probe. -/
def tapForce (t : K) : States :=
  fun i ψ => (p.share (Species.main (!i.side)))⁻¹ •
    Piper.cap t (K.sqrt (p.freq i)) (p.U 0 i ψ)

/-- Uniform active transverse response. -/
def tapped (t : K) : States :=
  (Hart.Theory.trans false (p.pair 0) (p.tapForce t) 0).1

/-- Additional contribution to detuning from response on the opposite ruling. -/
def tail (t : K) (i : Species) : K :=
  -p.share (Species.main (!i.side)) *
    (kip2 (p.U 0 i 0) ((p.pair 0).exchange false (p.U 0) (p.tapped t) i 0)).re

structure TapOK (t : K) : Prop where
  solves : (p.pair 0).Solves false (p.U 0) (p.tapForce t) 0 (p.tapped t) 0
  wave : ActiveWave false 0 (p.tapped t)
  centered (i) : i ∈ active false → ∀ ψ, Centered i (p.tapped t i ψ)
  tame (i) : i ∈ active false → ∀ ψ, LowTame (p.tapped t i ψ)
  const (i) : i ∈ active false → ∀ ψ, p.tapped t i ψ = p.tapped t i 0

/-- Active part of response as a function of the input canvas.
Keeping this function joint over canvases will allow derivative
tests whose longitude regularity is lower than that on the actual branch. -/
structure EchoOK (t : K) (y : (K → K) → Vars) : Prop where
  shift {V : K → K} : Canvas V → ∀ a, y (fun ψ => V (ψ+a)) = (y V).turn (-a)
  joint {P R : Type} [Reps P R] {S : Set P} {V : P → K → K} :
    LiftsOn (Function.uncurry V) (S ×ˢ Set.univ) →
    (∀ x ∈ S, Canvas (V x)) → Vars.Joint (fun x => y (V x)) S
  fog {n} {V : K → K → K} :
    (∀ s ∈ delta, Canvas (V s)) → (∀ ψ, Fog haze n 1 (fun s => V s ψ)) →
    ∀ i ∈ active false, ∀ j ψ,
      Fog haze n (p.k^2)⁻¹ (fun s => (y (V s)).m (col i) j ψ) ∧
      Fog haze n (p.k^2)⁻¹ (fun s => (y (V s)).f (col i) j ψ) ∧
      FogCap haze n p.k⁻¹ (fun s => (y (V s)).u (col i) j ψ - p.tapped t i ψ)
  agrees {W} : p.Cloth W → ∀ frm χ c,
    let s := p.seat W frm χ
    s.Active c →
    let z := s.resolvent false (s.strike (.tap c t))
    let a := y (p.light W)
    ∀ i ∈ active false, z.m (col i) = a.m (col i) ∧
      z.f (col i) = a.f (col i) ∧ z.u (col i) = a.u (col i)

def skySlope : Vars :=
  difZ (fun t => p.base ((1+t) • V)) 0 (1:K)

/-- Response to the sky strike, up to a small multiple of the response
to the constant tap, is the derivative along field scaling. -/
structure SkyMatch (sky tap : Vars) : Prop where
  agrees : ∃ δ : K, δ ≲ₖ[haze] p.k⁻¹ ∧
    let z := sky - δ • tap
    let x := p.skySlope V
    x.m = z.m ∧ x.f = z.f ∧
      ∀ i j ψ, across ((p.base V).u i j ψ) (x.u i j ψ) = z.u i j ψ

/-- Response criteria here require the shove input to be power-small. -/
def softTune : Tune → Prop
  | .shove δ => High 0 δ
  | _ => True

/-- Results on individual probes. To conclude the `notes` property
for taps one still needs smallness of `tail`. -/
structure Probe (s : Seat) (t : Tune) (y : Vars) : Prop where
  off {i} : ¬ s.Active i → y.m i = 0
  harm : y.harm = 0
  tangent (i j ψ) : kip2 (s.base.u i j ψ) (y.u i j ψ) = 0
  band (i) : i ≠ 0 → BandOK y i mar 0
  calm (i) : i ≠ 0 → Calm y i 1 1 1
  shove {δ} : t = .shove δ → ∃ M, High 0 M ∧ ∀ i, i ≠ 0 → Calm y i M M 1
  hush : t = .hush → y = 0
  tap {c v} : t = .tap c v → y.geo = 0 ∧
    ∀ i, p.used i →
      (y.nu (col i) / p.reed.freq (col i) - p.reed.listen s.board (col i) c v) -
          p.tail v i ≲ₖ[haze] p.k⁻¹
  notes : (∀ c v, t ≠ .tap c v) → p.reed.notes s t y

/-! ## Activation estimates -/

def Spills (s : Seat) : Prop :=
  ∀ j, SpillSource (s.base.bright 0 j) ∧ SpillWidth (s.bowl s.base 0 j).width

structure Broad (y : Vars) : Prop where
  harm : y.harm = 0
  band (i) : i ≠ 0 → BandOK y i mar (auxTop - p.r)

structure Spill (y : Vars) : Prop where
  m (i) : i ≠ 0 → Price 0 (y.m i)
  f (i) : i ≠ 0 → Price 0 (y.f i)
  u (i) : i ≠ 0 → ∀ j ψ, Price 0 (sob 5 (y.u i j ψ))
  m_lip (i) : i ≠ 0 → ∀ j ψ θ, Price 0 ((y.m i j ψ - y.m i j θ)/(ψ-θ))
  f_lip (i) : i ≠ 0 → ∀ j ψ θ, Price 0 ((y.f i j ψ - y.f i j θ)/(ψ-θ))
  u_lip (i) : i ≠ 0 → ∀ j ψ θ, Price 0 (sob 3 (y.u i j ψ - y.u i j θ)/(ψ-θ))

/-! ## Stationary seat certificate -/

variable (W : KS2 → K) (frm : KS3) (χ : Word)
local notation "s₀" => p.seat W frm χ
local notation "response(" t ")" => Seat.resolvent s₀ false (Seat.strike s₀ t)
local notation "dose" => Seat.resolvent s₀ false (-Seat.jdose s₀)

/-- Besides the principal responses, we record hypotheses
for the ensuing solution of the cell problem. -/
structure Stage : Prop where
  head : (s₀).Head p.meter true
  skew : (s₀).Skew false p.r
  wind : (s₀).wind (s₀).base = p.wind
  calm (i) : Calm (s₀).base i 1 (p.size / p.k) (p.meanFreq i)
  tip : p.Tip ((s₀).resolvent true (-(s₀).tilt))
  spaced : p.reed.Spaced (s₀).board table
  probe (t : Tune) : t.Fits (s₀).board → softTune t → p.Probe s₀ t response(t)
  sky (i) : (s₀).Active i →
    p.SkyMatch (p.light W) response(.sky) response(.tap i 0)
  broad : (s₀).Active 0 → p.Broad dose
  spill : (s₀).Active 0 → Spills s₀ → Spill dose

end Reel

/-! ## Contract -/

open Reel

class Stages [Loom] [Limit] [Hart.Theory] : Prop where
  piece (p : Reel) : ∑ i ∈ active false, p.piece i = 1
  piece_signed (p : Reel) : ∑ i ∈ active false, i.σ * p.piece i = p.j
  pair_zero (p : Reel) : p.pair 0 = Selection.kit.uniform p.freq p.z
  tuned {p : Reel} : p.Reach → Selection.kit.Tuned p.freq
  rates {p : Reel} {x : Modulation} : p.Reach → x.Valid → p.Rates x
  rates_joint {P R : Type} [Reps P R] {S : Set P} {p : P → Reel} {x : P → Modulation} :
    LiftsOn p S →
    (∀ i, LiftsOn (fun s : P × K => x s.1 i s.2) (S ×ˢ Set.univ)) →
    (∀ a ∈ S, (p a).Reach) → (∀ a ∈ S, (x a).Valid) →
    RatesJoint p x S
  rates_fog {n} {p : K → Reel} {x : K → Modulation} :
    (∀ t ∈ delta, (p t).Reach) → (∀ t ∈ delta, (x t).Valid) →
    (∀ t ∈ delta, (p t).ts = (p 0).ts) →
    Fog haze n 1 (fun t => (p t).j) →
    Fog haze n 1 (fun t => (p t).z) →
    (∀ i ψ, Fog haze n 1 (fun t => x t i ψ)) →
    RatesFog n p x
  roll {p : Reel} {V} : p.Reach → Canvas V → p.RollOK V
  roll_joint {P R : Type} [Reps P R] {S : Set P} {p : P → Reel} {V : P → K → K} :
    LiftsOn p S → LiftsOn (Function.uncurry V) (S ×ˢ Set.univ) →
    (∀ a ∈ S, (p a).Reach) → (∀ a ∈ S, Canvas (V a)) →
    ∀ i, LiftsOn (fun s : P × K => (p s.1).roll (V s.1) i s.2) (S ×ˢ Set.univ)
  roll_fog {n} {p : K → Reel} {V : K → K → K} :
    Sweep n p → (∀ t ∈ delta, Canvas (V t)) →
    (∀ ψ, Fog haze n 1 (fun t => V t ψ)) → RollFog n p V
  base {p : Reel} {V} : p.Reach → Canvas V → p.BaseOK V
  base_fog {n} {p : K → Reel} {V : K → K → K} :
    Sweep n p → (∀ t ∈ delta, Canvas (V t)) →
    (∀ ψ, Fog haze n 1 (fun t => V t ψ)) → BaseFog n p V
  tap {p : Reel} {t} : p.Reach → t ≲ₖ[haze] 1 → p.TapOK t
  echo {p : Reel} {t} : p.Reach → t ≲ₖ[haze] 1 → ∃ y, p.EchoOK t y
  meter_good {p : Reel} : p.Reach → p.meter.Good
  sweep_k {n} {p : K → Reel} :
    Sweep n p → Fog haze n (p 0).k (fun t => (p t).k)
  sweep_meter {n} {p : K → Reel} :
    Sweep n p → ∀ t ∈ delta, (p t).meter = (p 0).meter
  stage {p : Reel} {W} : p.Reach → p.Cloth W → ∀ frm χ, p.Stage W frm χ
  joint {P R : Type} [Reps P R] {S : Set P} {p : P → Reel} {W : P → KS2 → K}
    {frm : P → KS3} {χ : P → Word} :
    Thread p W S → LiftsOn frm S → LiftsOn χ S →
    Seat.HeadJoint (fun a => (p a).seat (W a) (frm a) (χ a))
      (fun a => (p a).meter) S true
  arc {p : K → Reel} {W : K → KS2 → K} :
    Loop p W → ∀ (frm : K → KS3) (χ : K → Word),
      Seat.HeadArc
        (fun t => let b := mon (p 0).meter.H * t; (p b).seat (W b) (frm t) (χ t))
        (p 0).meter true

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
