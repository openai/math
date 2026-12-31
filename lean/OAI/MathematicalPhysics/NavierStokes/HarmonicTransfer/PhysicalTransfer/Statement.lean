module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Basic
public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets
public import OAI.Analysis.PotentialTheory.BiotSavart.NewtonianKernel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalTransfer

open Analysis.AsymptoticField Set Metric Function
open Capacity (degree)
open scoped ContDiff

/-! ## 1. Common data -/

/-- A history (regular or singular port). -/
abbrev Waveform [Capacity] := ℝ → VJet degree

/-- The nominal data including reserved program. -/
structure Prelude [Capacity] where
  main : Waveform
  place : Waveform
  tail : Waveform
  launch : ℝ
  fade : ℝ → ℝ
  /-- Rate grade, common to the main and the additional command.
  Bounded independently of n. -/
  K : ℕ
  frac : ℝ
  dip : ℝ → ℝ

/-- String stress multiplier: full excursion `dip`, with intensity `frac`. -/
def Prelude.gamma [Capacity] (m : Prelude) (t : ℝ) :=
  1 - m.dip t * m.frac

/-- Pair of matched histories. `H`: regular, normalized like
commands at radius `Rc`. `J`: singular, at radius one. -/
structure Ports [Capacity] where
  H : Waveform
  J : Waveform

/-- Layer velocities. -/
structure Vel where
  b : ℝ → R3 → R3
  b1 : ℝ → R3 → R3

/-- Combined velocity of layer. -/
def Vel.combo (v : Vel) (τ : ℝ) (t : ℝ) (x : R3) :=
  v.b t x + τ • v.b1 t x

/-- Combined velocity of layer with startup cutoff, for exterior readings. -/
def Vel.source [Capacity] (v : Vel) (m : Prelude) (τ : ℝ) (t : ℝ) (x : R3) :=
  m.fade t • v.combo τ t x

namespace Regime
variable [Params] [Capacity] (u : Regime)

/-- Regular field for a command. -/
def eval (j : VJet degree) (x : R3) :=
  VJet.eval j (u.Rc⁻¹ • x)

/-- The regular port field. -/
def regular (p : Ports) (t : ℝ) := u.eval (p.H t)

/-- Field from the neighboring larger copy. -/
def plate (τ : ℝ) (p : Ports) (v : Vel) (s : ℝ) (x : R3) :=
  let t := u.phi s
  let y := u.center t + u.n⁻¹ • x
  u.n⁻¹ • (v.combo τ t y + u.regular p t y + u.boost)

end Regime

/-- Time support and budgets for commands. -/
structure Pulse [Capacity] (K : ℕ) (a b : ℝ) (f : Waveform) (D : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp {t} : f t ≠ 0 → t ∈ Ioo a b
  rate (j : ℕ) : j ≤ K → ∀ t, ‖iteratedDeriv j f t‖ ≤ D ^ (1 + j)


section
variable [Params]

/-- Working region for the material layer (where the incident is specified).
Use a much larger region (`workRad`) for some program requirements. -/
def Regime.workspace (u : Regime) (s : ℝ) (x : R3) : Prop :=
  ‖x‖ < u.readRad ∧ (u.issue ≤ s → 0.2 * u.rStar < ‖x - u.center s‖)

variable [Capacity]

/-- Incident from the through ports at a point of the working region,
with pure main replacing the regular port through tBack (early omission). -/
def Regime.incident (u : Regime) (m : Prelude) (p : Ports) (s : ℝ) (x : R3) : R3 :=
  (if s ≤ u.tBack then u.eval (m.main s) x else u.regular p s x) +
    (if u.issue ≤ s then
      u.n • VJet.outer (p.J (u.psi s)) (u.n • (x - u.center s)) else 0)

/-- The incident `v` agrees with the prescription. -/
structure Prescribed (u : Regime) (m : Prelude) (p : Ports) (v : ℝ → R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry v)
  support : ∃ r, ∀ s x, v s x ≠ 0 → ‖x‖ ≤ r
  pot : ∀ s x, u.workspace s x → IsPotentialAt (v s) x
  exact : ∀ s x, u.workspace s x → v s x = u.incident m p s x

end

namespace Layer

/-- On the slab, coordinates `(x, θ, z)` with the first two
read modulo 1. -/
def slab (h : ℝ) : Set R3 := {q | |q 2| < h}

/-- Deck translation for the torus. -/
def Deck (q : R3) : Prop :=
  (∃ k : ℤ, q 0 = k) ∧ (∃ k : ℤ, q 1 = k) ∧ q 2 = 0

/-- Notation for the proof: periodicity with respect to deck translations. -/
def Per {X : Type} (f : R3 → X) : Prop :=
  ∀ q q', Deck (q - q') → f q = f q'

/-- The possible support region: well inside the exterior read sphere,
and clearing the bore. -/
def region [Params] (u : Regime) (s : ℝ) (x : R3) : Prop :=
  ‖x‖ ≤ u.readRad / 2 ∧
    (u.issue ≤ s → 0.22 * u.rStar ≤ ‖x - u.center s‖)

/-- Kinematic data.

`a` is the **root** weight, `W` the tangent (with auxiliary extension).
`y` maps torus-slab labels to physical points.
-/
structure Body where
  «ω» : ℝ → R3 → R3
  ω1 : ℝ → R3 → R3
  a : ℝ → R3 → ℝ
  W : ℝ → R3 → R3
  y : ℝ → R3 → R3

/-- Leading velocity, with incident. -/
def field (v : Vel) (inc : ℝ → R3 → R3) (s : ℝ) (x : R3) : R3 :=
  inc s x + v.b s x

namespace Body

variable (L : Body)

/-- Tension force (`fw:tension`), with multiplier one and weight `a²`;
the expression is automatically zero where `a` is zero. -/
def force (s : ℝ) (x : R3) : R3 :=
  (L.a s x) ^ 2 • fderiv ℝ (fun y => ‖L.W s y‖⁻¹ • L.W s y) x (L.W s x)

/-- Vorticity equation residual (`fw:transport`). -/
def residual (v : Vel) (inc : ℝ → R3 → R3) (s : ℝ) (x : R3) : R3 :=
  deriv (L.ω · x) s - curl (fun y => cross (field v inc s y) (L.ω s y)) x

/-- First variation equation residual (`fw:var`); incident fixed. -/
def residual1 (γ : ℝ → ℝ) (v : Vel) (inc : ℝ → R3 → R3) (s : ℝ) (x : R3) : R3 :=
  deriv (L.ω1 · x) s -
    curl (fun y =>
      cross (field v inc s y) (L.ω1 s y) +
      cross (v.b1 s y) (L.ω s y) + γ s • L.force s y) x

end Body

variable [Params] [Spec] (u : Regime)

/-- Absolute precision through the requested joint derivative order. -/
def Precision (f : ℝ → R3 → R3) (s : ℝ) : Prop :=
  ∀ x (j : ℕ), j ≤ Spec.k →
    ‖iteratedFDeriv ℝ j (uncurry f) (s, x)‖ ≤ u.fine

abbrev cost : ℝ := u.P 980

/-- Coarse derivative costs on spatial scale `1/cost`, time scale
`lag(s)/cost`. Includes first actual time derivative with no lag loss. -/
structure Budget {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → R3 → E) (s : ℝ) (x : R3) : Prop where
  joint (j : ℕ) : j ≤ Spec.k → ∀ w : Fin j → ℝ × R3,
    (∀ i, |(w i).1| ≤ u.lag s / cost u ∧ ‖(w i).2‖ ≤ (cost u)⁻¹) →
    ‖iteratedFDeriv ℝ j (uncurry f) (s, x) w‖ ≤ cost u
  lip (j : ℕ) : j ≤ Spec.k → ∀ w : Fin j → R3,
    (∀ i, ‖w i‖ ≤ (cost u)⁻¹) →
    ‖iteratedFDeriv ℝ j (fun y => deriv (f · y) s) x w‖ ≤ cost u

/-- Support within a material core, using *spacetime* closed support. -/
def Core {E : Type} [Zero E] (L : Body) (s : ℝ) (r : ℝ) (f : ℝ → R3 → E) : Prop :=
  ∀ x, (s, x) ∈ tsupport (uncurry f) → ∃ q ∈ slab r, L.y s q = x

variable [Capacity] (m : Prelude) (v : Vel)

/-- Quick access to smoothness and harmonicity of both readings' inputs. -/
structure BiotLaw : Prop where
  smooth : ContDiff ℝ ∞ (uncurry v.b)
  smooth1 : ContDiff ℝ ∞ (uncurry v.b1)
  div : ∀ s x, coordDivergence (v.b s) x = 0
  div1 : ∀ s x, coordDivergence (v.b1 s) x = 0
  vortex : ∀ s ∈ Icc m.launch u.last, ∀ x, ¬ region u s x → curl (v.b s) x = 0
  vortex1 : ∀ s ∈ Icc m.launch u.last, ∀ x, ¬ region u s x → curl (v.b1 s) x = 0

variable (inc : ℝ → R3 → R3) (L : Body)

/-- Work of the full excursion (without intensity factor). -/
def profit (q : R3) (s : ℝ) :=
  ∫ t in m.launch..s, deriv m.dip t * ‖L.W t (L.y t q)‖

/-- Material torus and field laws at each time of the layer.

With the smoothness of `Valid`: on `slab 8` the curves `θ ↦ y(s,(x,θ,z))` are topological circles
(deck relation exactly, periods 1). `W` is their tangent with possibly different
speed; `a` and both vorticities are supported strictly in this tube.
The smooth extension of `W` must satisfy some conditions too, e.g. transport,
but the budgets and nonvanishing for `W` only concern this tube. -/
structure OnTube (s : ℝ) : Prop where
  deck : ∀ q ∈ slab 8, ∀ q' ∈ slab 8, L.y s q = L.y s q' ↔ Deck (q - q')
  det : ∀ q ∈ slab 8, (cost u)⁻¹ ≤ |(fderiv ℝ (L.y s) q).det|
  motion : ∀ q ∈ slab 8, deriv (L.y · q) s = field v inc s (L.y s q)
  inside : ∀ q ∈ slab 8, region u s (L.y s q)
  tangent : ∀ q ∈ slab 8, ∃ c : ℝ, 0 < c ∧ L.W s (L.y s q) = c • partialDeriv 1 (L.y s) q
  speed : ∀ q ∈ slab 8, (cost u)⁻¹ ≤ ‖L.W s (L.y s q)‖
  range : ∀ x, L.a s x ∈ Icc 0 1
  plateau : ∀ q ∈ slab 3.5, L.a s (L.y s q) = 1
  small_core : Core L s 3 L.ω
  weight_core : Core L s 7 L.a
  variation_core : Core L s 7 L.ω1
  extension : ∀ x, (s, x) ∈ tsupport (uncurry L.W) → region u s x

  transport (x) :
    deriv (L.W · x) s + fderiv ℝ (L.W s) x (field v inc s x) =
      fderiv ℝ (field v inc s) x (L.W s x)
  transport_weight (x) :
    deriv (L.a · x) s + fderiv ℝ (L.a s) x (field v inc s x) = 0
  alignment (x) : fderiv ℝ (L.a s) x (L.W s x) = 0
  force (x) : ContDiffAt ℝ ∞ (uncurry L.force) (s, x)
  base : Precision u (L.residual v inc) s
  variation : Precision u (L.residual1 m.gamma v inc) s

  budgets : ∀ x, Budget u L.ω s x ∧ Budget u L.ω1 s x ∧ Budget u L.a s x
  induced_budgets : ∀ x, ‖x‖ ≤ u.n →
    Budget u v.b s x ∧ Budget u v.b1 s x
  tube : ∀ q ∈ slab 8,
    Budget u L.W s (L.y s q) ∧ Budget u inc s (L.y s q)
  chart : ∀ q ∈ slab 8, Budget u L.y s q
  work : ∀ q ∈ slab 8, u.fine ≤ L.a s (L.y s q) →
    -u.fine ≤ profit m L q s ∧
    (0.40 ≤ s → (cost u)⁻¹ ≤ profit m L q s)

/-- The layer itself (incident specified separately).
A few laws hold even globally by choice of smooth extensions. -/
structure Valid : Prop where
  vorticity : ContDiff ℝ ∞ (uncurry L.ω)
  variation : ContDiff ℝ ∞ (uncurry L.ω1)
  tangent : ContDiff ℝ ∞ (uncurry L.W)
  weight : ContDiff ℝ ∞ (uncurry L.a)
  chart : ContDiff ℝ ∞ (uncurry L.y)
  div : ∀ s x, coordDivergence (L.ω s) x = 0
  div1 : ∀ s x, coordDivergence (L.ω1 s) x = 0
  solenoidal : ∀ s x, coordDivergence (L.W s) x = 0
  induced : ∀ s, v.b s = biotSavart 0 (L.ω s)
  induced1 : ∀ s, v.b1 s = biotSavart 0 (L.ω1 s)
  curl_eq : ∀ s, curl (v.b s) = L.ω s
  curl_eq1 : ∀ s, curl (v.b1 s) = L.ω1 s
  cold : ∀ x, ‖L.ω m.launch x‖ ≤ (u.P 248)⁻¹
  laws : ∀ s ∈ Icc m.launch u.last, OnTube u m v inc L s

end Layer

/-- Laws for the velocity pair, including a genuine material layer
inducing both velocities; evolution and first variation to precision. -/
structure LayerOK [Params] [Spec] [Capacity] (u : Regime) (m : Prelude) (p : Ports)
    (v : Vel) : Prop extends Layer.BiotLaw u m v where
  data : ∃ inc, Prescribed u m p inc ∧ ∃ L, Layer.Valid u m v inc L


section
open Bornology
open scoped Asymptotics

/-- Number of clock iterations before applying the freeze. -/
abbrev depth [P : Params] := P.K 1090

/-- Start as the identity; come to a halt. -/
def freeze (s : ℝ) := ∫ y in (0 : ℝ)..s, Real.smoothTransition (3 - 2000 * y)

namespace Regime

variable [Params] (u : Regime)

/-- Warp used for last truncation. -/
def warp (s : ℝ) := u.phi^[depth] (freeze (u.psi^[depth] s))

def threshold := u.phi^[depth] 0

/-- In particular for depth ≥ 2, slot times up to threshold cover
the first window and copies through depth minus two. -/
structure DelayOK : Prop where
  smooth : ContDiff ℝ ∞ u.warp
  slot : MapsTo u.warp u.slot u.slot
  early {s} : s ≤ u.threshold → u.warp s = s
  copies (j : ℕ) : j + 2 ≤ depth →
    MapsTo (u.phi^[j]) (Icc aStar u.issue) (u.slot ∩ Iic u.threshold)

variable [Capacity]

/-- Field for regular reading: parent's own layer + boost,
sampled in the cavity, with the child's velocity unit. -/
def cavity (τ : ℝ) (v : Vel) (s : ℝ) (x : R3) :=
  u.n⁻¹ • (v.combo τ (u.phi s) (u.center (u.phi s) + u.rStar • x) + u.boost)

/-- D, in child time. -/
def delivered (τ : ℝ) (v : Vel) : Waveform := fun s =>
  VJet.readInAt degree (1 / 8) 1 (u.cavity τ v s)

/-- E, layer's own emission with startup fade. -/
def broadcast (m : Prelude) (τ : ℝ) (v : Vel) : Waveform := fun s =>
  VJet.readOutAt degree u.readRad 1 (v.source m τ s)

/-- T H: from large to small. -/
def descend (p : Ports) : Waveform := fun s =>
  VJet.down u.n (u.Rc⁻¹ • u.center (u.phi s)) (p.H (u.phi s))

/-- S J: child contribution in the parent slot (zero before issue
as J is zero for sufficiently early times). -/
def ascend (p : Ports) : Waveform := fun s =>
  VJet.up u.n (u.center s) (p.J (u.psi s))

/-- The singular match partner before truncation:
one more reading + transfer of the final, truncated port. -/
def raw (m : Prelude) (τ : ℝ) (p : Ports) (v : Vel) : Waveform :=
  u.broadcast m τ v + u.ascend p

end Regime

variable [Params] [Capacity]

/-- Exterior asymptotics through velocity degree -(degree + 3). -/
def ExteriorJet (j : VJet degree) (f : R3 → R3) : Prop :=
  (fun x => f x - VJet.outer j x)
    =O[cobounded R3] (fun x => ‖x‖⁻¹ ^ (degree + 4))

/-- The four measurements give true Taylor, regular polynomial
and multipole data. -/
structure Readings (u : Regime) (m : Prelude) (τ : ℝ) (p : Ports) (v : Vel) : Prop where
  delivered : ∀ s ∈ u.slot, ∀ j ≤ degree,
    iteratedFDeriv ℝ j (VJet.eval (u.delivered τ v s)) 0 =
      iteratedFDeriv ℝ j (u.cavity τ v s) 0
  descend : ∀ s x, VJet.eval (u.descend p s) x =
    u.n⁻¹ • u.regular p (u.phi s) (u.center (u.phi s) + u.rStar • x)
  broadcast : ∀ s ∈ u.slot, ExteriorJet (u.broadcast m τ v s) (v.source m τ s)
  ascend : ∀ s, ExteriorJet (u.ascend p s) (fun x =>
    u.n • VJet.outer (p.J (u.psi s)) (u.n • (x - u.center s)))

/-- Time smoothness of readings. -/
structure ReadSmooth (u : Regime) (m : Prelude) (τ : ℝ) (p : Ports) (v : Vel) : Prop where
  delivered : ContDiff ℝ ∞ (u.delivered τ v)
  descend : ContDiff ℝ ∞ (u.descend p)
  broadcast : ContDiff ℝ ∞ (u.broadcast m τ v)
  ascend : ContDiff ℝ ∞ (u.ascend p)

variable [Spec]

/-- Coarse Lipschitz bound and higher derivative rates.
Higher rates can depend on time (via depth). -/
structure PortBudget (u : Regime) (f : Waveform) : Prop where
  lip : ∀ s ∈ u.slot, ‖deriv f s‖ ≤ u.P 980
  derivatives : ∀ j ≤ Spec.k, ∀ s ∈ u.slot,
    ‖iteratedDeriv j f s‖ ≤ u.P 980 * (u.P 980 / u.lag s) ^ j

/-- Match to internal precision through derivatives on times I. -/
def Ripple (u : Regime) (f : Waveform) (I : Set ℝ) : Prop :=
  ∀ j ≤ max Spec.k 1, ∀ s ∈ I,
    ‖iteratedDeriv j f s‖ ≤ min u.acc u.fine

/-- Solution requirements for harmonic matching. -/
structure PortMatch (u : Regime) (m : Prelude) (τ : ℝ) (p : Ports) (v : Vel) : Prop where
  smoothH : ContDiff ℝ ∞ p.H
  smoothJ : ContDiff ℝ ∞ p.J
  earlyH {s} : s ≤ 0.022 → p.H s = 0
  earlyJ {s} : s ≤ m.launch → p.J s = 0
  boundH : PortBudget u p.H
  boundJ : PortBudget u p.J
  boundRaw : PortBudget u (u.raw m τ p v)
  /-- The regular return is small from time $3/4$ to the end of the slot. -/
  late_regular_bound : ∀ s ∈ Icc 0.75 u.last, ‖p.H s‖ ≤ u.n ^ (-2.2 : ℝ)
  /-- The singular return is small over the entire slot. -/
  exterior_singular_bound : ∀ s ∈ u.slot, ‖p.J s‖ ≤ u.n ^ (-0.78 : ℝ)
  readings : Readings u m τ p v
  smooth : ReadSmooth u m τ p v
  delay : u.DelayOK

  regular : Ripple u (p.H - (u.delivered τ v + u.descend p)) u.slot
  singular : Ripple u (p.J - (u.raw m τ p v) ∘ u.warp) u.slot
  through : Ripple u (p.J - u.raw m τ p v) (u.slot ∩ Iic u.threshold)
  error : ∀ s ∈ u.slot, ‖p.J s - u.raw m τ p v s‖ ≤ u.acc

end

/-! ## 4. Program

The nominal data (`Prelude`) include the pure main shear, the reserved
program for after the user part, and the fade-in. Only small trims in the
placement and tipping windows are left open; `place` and `tail` are nominal
choices and `place'`, `tail'` actual choices, all in the same class `After`.

`score` using the actual choices is the prescribed program. The argument
`command` here is the user's rule **addition** evaluated at the diagnostics.
-/

section
variable [Params] [Spec] [Capacity]

def Regime.workRad (u : Regime) := u.Rc ^ (0.70 : ℝ)

def Regime.tipEnd (u : Regime) := 2 / 5 - (u.e 190)⁻¹

/-- Reserved program for after the user part. The placement window is
suppressed on the main workspace. -/
structure After (u : Regime) (place tail : Waveform) : Prop where
  place_pulse : Pulse Spec.k u.tPlace u.tBack place (u.e 138)
  tail_pulse : Pulse Spec.k u.tBack 0.75 tail u.T
  suppressed : ∀ j ≤ Spec.k, ∀ t x, ‖x‖ ≤ u.workRad →
    ‖u.eval (iteratedDeriv j place t) x‖ ≤ u.acc * u.e 138 ^ j

/-- Specification of the excursion of the multiplier. -/
structure Excursion (u : Regime) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp {t} : f t ≠ 0 → t ∈ Ioo 0.30 0.37
  range : ∀ t, f t ∈ Icc 0 1
  peak : ∃ t, f t = 1
  rate : ∀ j ≤ Spec.k, ∀ t, |iteratedDeriv j f t| ≤ u.e 207 ^ j

/-- Specification of nominal data. -/
structure Tuned (u : Regime) (m : Prelude) : Prop where
  launch : m.launch ∈ Ioo 0.29 0.30
  main : Pulse m.K (m.launch + (u.e 212)⁻¹) (0.30 - (u.e 212)⁻¹) m.main (u.e 207)
  degree_two : ∀ t (i : Fin (degree + 1)), 2 < i.val → m.main t i = 0
  afterRun : After u m.place m.tail
  fade_smooth : ContDiff ℝ ∞ m.fade
  fade_zero : ∀ t, t ≤ m.launch → m.fade t = 0
  fade_one : ∀ t, m.launch + (u.e 212)⁻¹ ≤ t → m.fade t = 1
  fade_range : ∀ t, m.fade t ∈ Icc 0 1
  fade_rate : ∀ j ≤ Spec.k, ∀ t, |iteratedDeriv j m.fade t| ≤ u.e 207 ^ j
  high : Spec.k ≤ m.K
  dip : Excursion u m.dip
  rest : m.launch + (u.e 212)⁻¹ < 0.30 - (u.e 212)⁻¹

/-- Program, including actual choices in the reserved portion. -/
def score (m : Prelude) (command place' tail' : Waveform) : Waveform :=
  m.main + command + place' + tail'

/-- Allowed trim, measured in full coefficient norm. -/
def Trim (u : Regime) (a b : ℝ) (change : Waveform) : Prop :=
  (∀ t, change t ≠ 0 → t ∈ Ioo a b) ∧
  (∀ j ≤ Spec.k, ∀ t, ‖iteratedDeriv j change t‖ ≤ u.T ^ (-(1e35 : ℝ)) * u.T ^ j)

/-- Agreement of the regular port with the actual program through onset.

Includes the omission estimate on the workspace: in the early windows
the regular field and pure main are close, even with commands and trim.

Also the Wind diagnostic comparison with using neighboring fields.
In side velocity units, compare layer source with:
layer source plus plate, minus commanded program.
Thus the layer-source term cancels; we write just the difference here.
As in the Wind reading use the launch fade for the layer source (the
plate already uses post-fade times, and no child singular field is active
on the diagnostic interval).
-/
structure Agreement (u : Regime) (m : Prelude) (program : Waveform) (τ : ℝ)
    (p : Ports) (v : Vel) : Prop where
  match_program : ∀ j ≤ Spec.k, ∀ t ∈ Icc aStar u.onset,
    ‖iteratedDeriv j (p.H - program) t‖ ≤ u.acc * u.e 138 ^ j
  omission : ∀ j ≤ Spec.k, ∀ t ∈ Icc m.launch u.tBack, ∀ x, ‖x‖ ≤ u.workRad →
    ‖u.eval (iteratedDeriv j (p.H - m.main) t) x‖ ≤ u.acc * u.e 138 ^ j
  neighbor : ∀ t ∈ Icc 0.1 u.tPlace, ∀ x, ‖x‖ ≤ 2 →
    ‖u.rSide⁻¹ • (u.plate τ p v t (u.ofSide x) - u.eval (program t) (u.ofSide x))‖ ≤ u.acc

/-- Match with the program for some allowed trims in the reserved portions. -/
def ProgramMatch (u : Regime) (m : Prelude) (command : Waveform) (τ : ℝ)
    (p : Ports) (v : Vel) : Prop :=
  ∃ place' tail', After u place' tail' ∧
    Trim u u.tPlace u.tBack (place' - m.place) ∧
    Trim u 0.37 u.tipEnd (tail' - m.tail) ∧
    Agreement u m (score m command place' tail') τ p v

end


/-- Ordered derivatives up to a given order. -/
abbrev DiffWord (n : ℕ) := (Σ j : Fin (n + 1), Fin j.val → Fin 3)

/-- Center and normalized Taylor data of the inverse return. Sup metric over
derivative words, with each value in Euclidean 3-space. -/
abbrev RKey [Spec] := DiffWord Spec.L → R3

/-- Paths in the two stages of particle return (side to issue; issue to entrance).
Frames and time coordinates of the respective slots. Labels: arrival coords. -/
structure Passage where
  parent : ℝ → R3 → R3
  child : ℝ → R3 → R3

namespace Regime
variable [Params] [Spec] (u : Regime)

/-- Use normalized ordered derivatives (including order zero). -/
def labelJet (k : ℚ) (n : ℕ) (f : R3 → R3) (x : R3) : DiffWord n → R3 :=
  fun j => iteratedFDeriv ℝ j.fst.val f x (fun i => (u.P k)⁻¹ • unitVec (j.snd i))

def rjet (f : R3 → R3) (x : R3) : RKey := u.labelJet 400 Spec.L f x

/-- Alignment target, diagonal linear in side/arrival units. -/
def diag (x : R3) : R3 :=
  !₂[u.Rc⁻¹ * x 0, u.Rc⁻¹ * x 1, (u.Rc ^ 2 / u.n ^ 3) * x 2]

def forecast : RKey := u.rjet u.diag 0

/-- Narrow allowed region of diagnostics around the prediction. -/
def keys : Set RKey := closedBall u.forecast (u.P 490)⁻¹

theorem forecast_mem : u.forecast ∈ u.keys :=
  mem_closedBall_self (inv_nonneg.mpr (u.P_pos _).le)

/-- Measured aperture (arrival coordinates). -/
def arrival : Set R3 := closedBall 0 (u.P 390)⁻¹

/-- Inverse return from arrival coordinates to side coordinates. -/
def inverse (c : Passage) (x : R3) : R3 :=
  u.rSide⁻¹ • (c.parent u.tPlace x - u.pSide)

/-- Value read from the return diagnostic. -/
def key (c : Passage) : RKey := u.rjet (u.inverse c) 0

/-- Motion in one stage. Tangency, location, and label-jet control to one
order higher than requested for return diagnostics, at a wider width. -/
structure Leg (I : Set ℝ) (v f : ℝ → R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry f)
  motion : ∀ t ∈ I, ∀ x ∈ u.arrival,
    HasDerivAt (fun s => f s x) (v t (f t x)) t ∧
    ‖f t x‖ ≤ u.rSide * u.e 1045 ∧
    ‖u.labelJet 380 (Spec.L + 1) (f t) x‖ ≤ u.P 380

/-- Paths in both stages follow the designated velocities and exhibit alignment
on this aperture, also through the requested order of derivatives. -/
structure Returns (v w : ℝ → R3 → R3) (c : Passage) : Prop where
  parent : u.Leg (Icc u.tPlace u.issue) v c.parent
  child : u.Leg (Icc aStar 0.021) w c.child
  issue : ∀ x ∈ u.arrival,
    c.parent u.issue x = u.center u.issue + u.n⁻¹ • c.child aStar x
  entrance : ∀ x ∈ u.arrival, c.child 0.021 x = u.rSide • x
  align : ∀ x ∈ u.arrival, dist (u.rjet (u.inverse c) x) (u.rjet u.diag x) ≤ u.acc
  allowed : u.key c ∈ u.keys

/-- Return measurement and comparison with the neighboring-source version
(regular field replaced by plate field in both stages). -/
structure Diagnoses [Capacity] (τ : ℝ) (p : Ports) (v : Vel) (k : RKey) : Prop where
  passages : ∃ c c',
    u.Returns (v.combo τ + u.regular p) (u.regular p) c ∧ k = u.key c ∧
    u.Returns (v.combo τ + u.plate τ p v) (u.plate τ p v) c' ∧
    dist k (u.key c') ≤ u.acc

theorem Diagnoses.allowed {u : Regime} [Capacity] {τ p v k}
    (h : u.Diagnoses τ p v k) : k ∈ u.keys := by
  obtain ⟨_, _, hc, rfl, _⟩ := h.passages
  exact hc.allowed

end Regime

/-! ## 6. Prescription

Compare `CW.o3`. We use our own schedule and geometry.
Minus window opens .022; shear and plus occupy the observation interval
[.1,`tPlace`]. The rule can supply command additions on this whole
(.022,`tPlace`) window, as long as they are tame, have sufficient
suppression on an enlarged main region (from launch), and depend
Lipschitzly on the diagnostic inputs. In particular one could have
large changes of command in early-minus, or additions in shear as well
as plus.

For dependence on field data we allow the whole observation interval
and a fixed ball of side radius (.2); so e.g. rules using a smaller
ball (.15) are supported too. Only smooth field data are used. Functions
global; Lipschitz condition against just the observation norm implies
extensionality. For return data we require the rule just on a narrow
box near a forecast (`Regime.keys`). Rate conditions through a finite
number `K` of derivatives.
-/

/-- Side field history. -/
abbrev Air := ℝ → R3 → R3

/-- Rule supplying **additions** to the early program. -/
abbrev Rule [Capacity] [Spec] := Air → RKey → Waveform

/-- Observation region, in side coordinates. -/
abbrev stage := closedBall (0 : R3) 0.2

namespace Regime
variable [Params] (u : Regime)

/-- Observation times. -/
abbrev viewing := Icc 0.1 u.tPlace

/-- Reading of the side field diagnostic from velocity data. -/
def air [Capacity] (m : Prelude) (τ : ℝ) (v : Vel) : Air :=
  fun t x => u.rSide⁻¹ • v.source m τ t (u.ofSide x)

/-- Admissible field input. -/
structure Light (w : Air) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry w)
  pot : ∀ t ∈ u.viewing, IsPotentialOn (w t) stage
  small : ∀ t ∈ u.viewing, ∀ x ∈ stage, ‖w t x‖ ≤ u.T ^ (-1e38 : ℝ)
  rate : ∀ t ∈ u.viewing, ∀ x ∈ stage, ‖deriv (w · x) t‖ ≤ u.T ^ (-1e38 : ℝ)

/-- Admissibility of the user's rule for program choices. -/
structure Eligible [Capacity] [Spec] (m : Prelude) (r : Rule) : Prop where
  pulse {w k} : u.Light w → k ∈ u.keys →
    Pulse m.K 0.022 u.tPlace (r w k) (u.e 142)
  suppress {w k} : u.Light w → k ∈ u.keys →
    ∀ t, m.launch ≤ t → ∀ x, ‖x‖ ≤ u.Rc ^ (0.76 : ℝ) →
      ‖u.eval (r w k t) x‖ ≤ (u.P 1031)⁻¹
  lip_air {w w' k δ} : u.Light w → u.Light w' → k ∈ u.keys → 0 ≤ δ →
    (∀ t ∈ u.viewing, ∀ x ∈ stage, ‖w t x - w' t x‖ ≤ δ) →
    ∀ t, ‖r w k t - r w' k t‖ ≤ u.P 248 * δ
  lip_key {w k k'} : u.Light w → k ∈ u.keys → k' ∈ u.keys →
    ∀ t, ‖r w k t - r w k' t‖ ≤ u.P 1012 * dist k k'

/-- In particular, there are eligible rules. -/
theorem eligible_zero [Capacity] [Spec] (m : Prelude) :
    u.Eligible m 0 := by
  have hP j := (u.P_pos j).le
  constructor
  · intro _ _ _ _
    change Pulse _ _ _ 0 _
    refine ⟨contDiff_const, fun hn => (hn rfl).elim, ?_⟩
    intro j _ t
    rw [iteratedDeriv_const_zero, norm_zero]
    exact pow_nonneg ((u.e_pos _).le) _
  · intro _ _ _ _ _ _ _ _
    change ‖VJet.evalL _ 0‖ ≤ _
    rw [map_zero, norm_zero]
    exact inv_nonneg.mpr (hP _)
  · intro _ _ _ _ _ _ _ hd _ _
    simp only [Pi.zero_apply, sub_self, norm_zero]
    exact mul_nonneg (hP _) hd
  · intro _ _ _ _ _ _ _
    simp only [Pi.zero_apply, sub_self, norm_zero]
    exact mul_nonneg (hP _) dist_nonneg

end Regime

/-! ## 7. Two-way transfer -/

open Filter

namespace Regime
variable [Params] [Spec] (u : Regime)

/-- Solution at a fixed stress coefficient. -/
def Solvable [Capacity] (m : Prelude) (r : Rule) (τ : ℝ) : Prop :=
  ∃ (p : Ports) (v : Vel) (k : RKey),
    LayerOK u m p v ∧ PortMatch u m τ p v ∧
    u.Light (u.air m τ v) ∧ u.Diagnoses τ p v k ∧
    ProgramMatch u m (r (u.air m τ v) k) τ p v

/-- The chosen nominal data support transfer with any allowed rule,
for any stress coefficient within the prescribed bound. -/
def Perfect [Capacity] (m : Prelude) : Prop :=
  ∀ r, u.Eligible m r → ∀ τ, |τ| ≤ (u.P 270)⁻¹ → u.Solvable m r τ

/-- Successful two-way transfer (for these requests, grade ceiling
and excursion fraction). -/
def Matched (top : ℕ) (frac : ℝ) : Prop :=
  ∃ _ : Capacity, Capacity.PortLaw ∧ ∃ m, Tuned u m ∧
    m.frac = frac ∧ m.K ≤ top ∧ u.Perfect m

end Regime

def Success [Params] [Spec] : Prop :=
  ∃ top, ∀ᶠ n : ℕ in atTop,
    ∃ u : Regime, u.n = n ∧ ∀ frac ∈ Icc 0 1, u.Matched top frac

/-- Our version of two-way harmonic transfer on the reals. -/
def TwoWay : Prop :=
  ∀ᶠ p in separated, ∀ [Spec], @Success p _

end HarmonicTransfer.PhysicalTransfer

end

end OAI.MathematicalPhysics.NavierStokes
