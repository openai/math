module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Rigging
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Basics
import OAI.Analysis.IncompressibleFlow.Vorticity.Statements


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Phys

open VortexLayer

/-! ## Fields, regularity and equations -/

/-- Parameter, time, space. -/
abbrev Fam (E : Type*) := ℝ → ℝ → R3 → E

/-- Parameter derivative. For physical fields it's at fixed position. -/
def dParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fam E) (u t : ℝ) (x : R3) : E :=
  deriv (fun a => f a t x) u

/-- Whether viscous; crude jet order and budget; radius in parameter space. -/
structure Course where
  vis : Bool
  k : ℕ
  A : ℝ
  r : ℝ

/-- Admissible parameter. -/
def Course.hits (c : Course) (u : ℝ) : Prop := |u| ≤ c.r

/-- Where we also work with the tangent (in Euler just at zero). -/
def Course.turns (c : Course) (u : ℝ) : Prop :=
  c.hits u ∧ (c.vis = false → u = 0)

/-- Crude jet order, given target order `k`. -/
def crudeOrder (k : ℕ) := 130 * (k + 100)

/-- Budgets for Fast through Early. -/
def head (p : TierBudgets) (k : ℕ) : Course := ⟨true, crudeOrder k, p.tierBudget 269000, 0.85⟩

/-- Viscous budgets through endpoint. -/
def complete (p : TierBudgets) (k : ℕ) : Course := ⟨true, crudeOrder k, p.tierBudget 269000, 0.75⟩

/-- Euler budgets. -/
def euler (p : TierBudgets) (k : ℕ) : Course := ⟨false, crudeOrder k, p.bond 130000, 1⟩

/-- First-order variation with second-order remainder; in viscous case also joint
parameter-space jet, all at a fixed time. Thus on `S`, `dParam` is a genuine derivative
where `turns` holds in the interior of the range (also at viscous endpoints
if order is positive). -/
structure Shot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Course) (f : Fam E) (t : ℝ) (S : Set R3) : Prop where
  base (u : ℝ) : c.hits u → JetBoundOn c.k 1 1 (f u t) S c.A
  tan (u : ℝ) : c.turns u → JetBoundOn c.k 1 1 (dParam f u t) S c.A
  error (u z : ℝ) : c.turns u → c.hits z →
    JetBoundOn c.k 1 1 (f z t - f u t - (z - u) • dParam f u t) S (c.A * (z - u) ^ 2)
  joint (u : ℝ) : c.vis = true → c.hits u → ∀ x ∈ S,
    JetBoundAt c.k 1 1 (fun z : ℝ × R3 => f z.1 t z.2) (u, x) c.A

/-- Global torus regularity on a time set, with variation. -/
structure Rounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Course) (L : ℝ) (I : Set ℝ) (f : Fam E) : Prop where
  reg (u : ℝ) : c.hits u → CxPer c.k L (f u) I
  tan (u : ℝ) : c.turns u → CxPer c.k L (dParam f u) I
  shot : ∀ t ∈ I, Shot c f t univ

/-- Viscosity (`ν u`), advecting velocity, vorticity, impulse. -/
structure Pool where
  ν : ℝ → ℝ
  v : Fam R3
  w : Fam R3
  m : Fam R3

/-- Regularity, curl identities and chamber equations, impulse in Lie gauge.
Used after release in viscous case, throughout in Euler case. See separately e.g.
`Pool.Driven` for the Biot–Savart coupling with incident field. -/
structure Pool.Flows (f : Pool) (c : Course) (L : ℝ) (I : Set ℝ) : Prop where
  vort : Rounds c L I f.w
  impulse : Rounds c L I f.m
  drift (u : ℝ) : c.hits u → CxRPer c.k L (f.v u) I
  div (u : ℝ) : c.hits u → ∀ t ∈ I, coordDivergence (f.v u t) = 0
  curl_m (u : ℝ) : c.hits u → ∀ t ∈ I, curl (f.m u t) = f.w u t
  curl_var (u : ℝ) : c.turns u → ∀ t ∈ I, curl (dParam f.m u t) = dParam f.w u t
  eqn_m (u : ℝ) : c.hits u → Impulses (fun _ => f.ν u) (f.v u) 0 (f.m u) I
  eqn_w (u : ℝ) : c.hits u → VorticityEquation (fun _ => f.ν u) (f.v u) 0 (f.w u) I

/-! ## Chart state -/

/-- Longitude displacement and its forcing (physical coordinates); state (chart
coordinates). The displacement vanishes in Fast. The state includes impulse,
vorticity, displacement and physical gradient of displacement, in frame units. -/
structure Plot where
  ℓ : Fam ℝ
  fℓ : Fam ℝ
  gs : Fam GS

namespace Plot

/-- From flat to moved label (longitude shift). -/
def forward (g : Plot) (q : Frame) (u t : ℝ) (x : R3) : R3 :=
  x + g.ℓ u t (q.F t x) • ez

/-- Inverse longitude shift via state, on its domain of validity. -/
def back (g : Plot) (q : Frame) (u t : ℝ) (x : R3) : R3 :=
  q.flat t x (g.gs u t x)

/-- Data for the local spectrum theorem. `shift` and `pulled` on a patch of this
body are just `forward` and `readState`. -/
def body (g : Plot) (f : Pool) (H : ℝ → R3 → R3) (u : ℝ) : Graph.Body where
  ν := fun _ => f.ν u
  H := H
  v := f.v u
  m := f.m u
  w := f.w u
  δ := g.ℓ u
  fm := 0
  fw := 0
  fδ := g.fℓ u

/-- Algebraic graph identities in an interior region, at a fixed time and parameter. -/
structure Reads (g : Plot) (q : Frame) (f : Pool) (u t : ℝ) (S : Set R3) : Prop where
  encode : ∀ x ∈ S, g.gs u t (g.forward q u t x) = q.readState t (f.m u t) (f.w u t) (g.ℓ u t) x
  pull : ∀ x ∈ S, g.gs u t x = q.readState t (f.m u t) (f.w u t) (g.ℓ u t) (g.back q u t x)
  left : LeftInvOn (g.back q u t) (g.forward q u t) S
  right : RightInvOn (g.back q u t) (g.forward q u t) S
  small : ∀ x ∈ S, ‖g.ℓ u t (q.F t x)‖ ≤ q.R t ^ (-3.2 : ℝ)
  grad : ∀ x ∈ S, ‖fderiv ℝ (g.ℓ u t) (q.F t x)‖ ≤ q.R t ^ (-2.2 : ℝ)

/-- Valid longitude and state history on chart region `S`. Includes local equations
on patches (`eqns`) with freedom to vary the nominal viscosity parameter `V` (for instance,
changing vertical budget on an Euler interval). -/
structure Works (g : Plot) (q : Frame) (f : Pool) (c : Course) (L : ℝ)
    (H : ℝ → R3 → R3) (I : Set ℝ) (S : Set R3) : Prop where
  lon : Rounds c L I g.ℓ
  periodic : ∀ t ∈ I, ∀ u : ℝ, c.hits u → ZPer q.per (g.gs u t)
  fixed (u : ℝ) : c.hits u → q.fast = true → ∀ t ∈ I, g.ℓ u t = 0
  reads : ∀ t ∈ I, ∀ u : ℝ, c.hits u → g.Reads q f u t S
  gs : ∀ t ∈ I, Shot c g.gs t S
  eqns : ∀ u : ℝ, c.hits u → ∀ V w B, box w B 6 ⊆ S → ∀ I' ⊆ I,
    (g.body f H u).Equations ⟨{q with V := V}, w, B⟩ I' (g.gs u)

/-- Size bound on the exact state; needn't include variation. -/
def Small (g : Plot) (c : Course) (I : Set ℝ) (S : Set R3) (M : ℝ) : Prop :=
  ∀ u : ℝ, c.hits u → ∀ t ∈ I, ∀ x ∈ S, ‖g.gs u t x‖ ≤ M

end Plot

/-! ## Gauges for the variation

The curl of the impulse variation should give the vorticity variation. But to
get a *small* potential with that curl we can add a gradient.
-/

/-- Corrected impulse variation, with scalar gauge `B`. -/
def pot (m' : R3 → R3) (B : R3 → ℝ) :=
  m' + grad B

/-- Slice gauge works. -/
structure Pool.Spool (f : Pool) (L u t : ℝ) (B : R3 → ℝ) : Prop where
  reg : SpatiallyPeriodic 10 L B
  curl_pot : curl (pot (dParam f.m u t) B) = dParam f.w u t

/-- Global impulse and corrected variation estimates, for pricing far velocity. -/
structure Pool.Light (f : Pool) (c : Course) (L : ℝ) (R : ℝ → ℝ)
    (I : Set ℝ) : Prop where
  base : ∀ t ∈ I, ∀ u, c.hits u → ∀ x, ‖f.m u t x‖ ≤ R t ^ (-1.4 : ℝ)
  tan : ∀ t ∈ I, ∀ u, c.turns u → ∃ B, f.Spool L u t B ∧
    ∀ x, ‖pot (dParam f.m u t) B x‖ ≤ R t ^ (-1.4 : ℝ)

/-! ## Restriction in time -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Course} {L : ℝ} {I J : Set ℝ}

lemma Rounds.mono {f : Fam E} (h : Rounds c L J f) (sub : I ⊆ J) :
    Rounds c L I f where
  reg u hu := (h.reg u hu).mono sub
  tan u hu := (h.tan u hu).mono sub
  shot _ ht := h.shot _ (sub ht)

lemma Pool.Flows.mono {f : Pool} (h : f.Flows c L J) (sub : I ⊆ J) :
    f.Flows c L I where
  vort := h.vort.mono sub
  impulse := h.impulse.mono sub
  drift u hu := (h.drift u hu).mono sub
  div u hu _ ht := h.div u hu _ (sub ht)
  curl_m u hu _ ht := h.curl_m u hu _ (sub ht)
  curl_var u hu _ ht := h.curl_var u hu _ (sub ht)
  eqn_m u hu := (h.eqn_m u hu).mono sub
  eqn_w u hu := (h.eqn_w u hu).mono sub

lemma Plot.Works.mono {g : Plot} {q : Frame} {f : Pool} {H S}
    (h : g.Works q f c L H J S) (sub : I ⊆ J) :
    g.Works q f c L H I S where
  lon := h.lon.mono sub
  periodic _ ht := h.periodic _ (sub ht)
  fixed u hu hfast _ ht := h.fixed u hu hfast _ (sub ht)
  reads _ ht := h.reads _ (sub ht)
  gs _ ht := h.gs _ (sub ht)
  eqns u hu V w B hB I' sub' := h.eqns u hu V w B hB I' (sub'.trans sub)

lemma Pool.Light.mono {f : Pool} {R}
    (h : f.Light c L R J) (sub : I ⊆ J) : f.Light c L R I where
  base _ ht := h.base _ (sub ht)
  tan _ ht := h.tan _ (sub ht)

end

/-! ## Viscous history -/

/-- Total impulse and vorticity at release, pulled to port chart in cell units. -/
def Pool.dock (f : Pool) (d : Rigging) (u : ℝ) : Purify.Pair where
  m x := (d.p.a * d.h ^ 3)⁻¹ •
    transp (fderiv ℝ d.port.cell x) (f.m u release (d.port.cell x))
  W x := d.p.a⁻¹ •
    (fderiv ℝ d.port.cell x).inverse (f.w u release (d.port.cell x))

local notation "VF" => ℝ → R3 → R3

/-- Viscous record, including Fast and slow (= graph mode) plots of both
U (larger body) and T (inserted). Only T's plot needs to continue in Late. -/
structure Tape extends Pool where
  fastU : Plot
  fastT : Plot
  slowU : Plot
  slowT : Plot

/-- Vorticity part. -/
def Pool.viscous (f : Pool) : Viscous := ⟨f.w⟩

/-- Viscous incident field, including extra defect. -/
def Pool.inc (d : Rigging) (s : Scan) (u : ℝ) :=
  (s.pt u).ambient d.plan + (s.pt u).e

/-- Viscosity and velocity tied to the input line. -/
structure Pool.Driven (f : Pool) (d : Rigging) (s : Scan) : Prop where
  viscosity (u : ℝ) : f.ν u = (s.pt u).ν d.p
  velocity (u : ℝ) : f.v u = induced d.L (Pool.inc d s u) (f.w u)

/-- BS split radius in units of inverse depth. -/
def nearScale (d : Rigging) := (d.p.tierBudget 151000)⁻¹

/-- Fast frame size budget. -/
def fastCost (d : Rigging) := d.p.T ^ (0.00001 : ℝ)

/-- Property of values and all secants (both bases in range). -/
structure Along {E : Type*} [Sub E] [SMul ℝ E] (c : Course)
    (f : ℝ → E) (P : E → Prop) : Prop where
  base (u : ℝ) : c.hits u → P (f u)
  sec (u v : ℝ) : c.hits u → c.hits v → P ((v - u)⁻¹ • (f v - f u))

/-- Fast chart estimates, including entrance vertical jet at diffusion length, and
velocity prices for the spectral and area arguments. `velocity`: compare total to
reference `H`. `model`: compare that difference to velocity `u₀` of nominal spectator
wave. `near`: local BS piece negligible at this precision. All three with first
spatial derivatives along frame columns (see `beta`). -/
structure Fast (d : Rigging) (k : ℕ) (f : Pool) (q : Frame) (S : Set R3)
    (g : Plot) (u₀ : VF) : Prop where
  works : g.Works q f (head d.p k) d.L d.H (Icc release d.g) S
  size : g.Small (head d.p k) (Icc release d.g) S (fastCost d)
  vertical : Along (head d.p k) (fun u => g.gs u release) fun a =>
    ∀ x ∈ S, JetBoundAt (120 * (k + 100)) 1 1
      (fun z : ℝ => a (x + (q.d release * z) • ez)) 0 (fastCost d)
  velocity : ∀ t ∈ Icc release d.g, ∀ x ∈ S,
    Along (head d.p k) (fun u => q.beta t x (f.v u t - d.H t))
      (fun v => ‖v‖ ≤ d.p.T ^ (-0.05 : ℝ))
  model : ∀ t ∈ Icc release d.g, ∀ x ∈ S,
    Along (head d.p k) (fun u => q.beta t x (f.v u t - d.H t) - q.beta t x (u₀ t))
      (fun v => ‖v.1‖ ≤ d.p.T ^ (-0.9 : ℝ) ∧ ‖v.2‖ ≤ d.p.E ^ (-19 : ℝ))
  near : ∀ t ∈ Icc release d.g, ∀ x ∈ S,
    Along (head d.p k) (fun u => q.beta t x (biotSavart (nearScale d / q.R t) (f.w u t)))
      (fun v => ‖v‖ ≤ d.p.E ^ (-20 : ℝ))

/-- Chart estimates in Early; now with longitude evolution. -/
structure EarlyPlot (d : Rigging) (k : ℕ) (f : Pool) (q : Frame) (S : Set R3)
    (g : Plot) : Prop where
  works : g.Works q f (head d.p k) d.L d.H (Icc d.g d.b) S
  size : g.Small (head d.p k) (Icc d.g d.b) S (d.p.E ^ 20)
  start (u : ℝ) : (head d.p k).hits u → g.ℓ u d.g = 0

/-- Through Fast and Early: physical solution and both charts. -/
structure Tape.Early (f : Tape) (d : Rigging) (s : Scan) (k : ℕ)
    (u₀ : VF) : Prop extends f.Driven d s where
  flows : f.Flows (head d.p k) d.L (Icc release d.b)
  fastU : Fast d k f.toPool d.fastU d.litU f.fastU u₀
  fastT : Fast d k f.toPool d.fastT d.litT f.fastT u₀
  slowU : EarlyPlot d k f.toPool d.slowU d.litU f.slowU
  slowT : EarlyPlot d k f.toPool d.slowT d.litT f.slowT
  light : f.Light (head d.p k) d.L d.R (Icc d.g d.b)

/-- Physical size in powers of depth. -/
structure Pool.Prices (f : Pool) (u t : ℝ) (B : R3 → ℝ)
    (x : R3) (R A : ℝ) : Prop where
  impulse : ‖f.m u t x‖ ≤ A / R ^ 2
  vortex : ‖f.w u t x‖ ≤ A / R
  scalar : |B x| ≤ A / R ^ 3
  gauge : ‖pot (dParam f.m u t) B x‖ ≤ A / R ^ 2

/-- Hypothesis to unlock Late. At checkpoint `b` require localized prices within U:
good even in the core of T and wings; much stronger off both. We ask only for a
gauge at this time. Registration will supply such a gauge
from graph estimates (including separation); the physical argument will splice it
into an old one, without changing impulse or vorticity. -/
def Pool.Reset (f : Pool) (d : Rigging) (k : ℕ) : Prop :=
  ∀ u : ℝ, |u| ≤ 0.80 → ∃ B : R3 → ℝ,
    IsPer d.L B ∧ JetBoundOn (20 * (k + 100)) 1 1 B univ (d.p.tierBudget 269500) ∧
    ∀ x : R3, 0.87 ≤ d.ufire d.b x →
      f.Prices u d.b B x (d.R d.b) (d.p.tierBudget 174000) ∧
      (d.tfire d.b x ≤ 0.97 → d.wfire d.b x ≤ 0.97 →
        f.Prices u d.b B x (d.R d.b) (d.p.D ^ (0.12 : ℝ)))

/-- Endpoint jets, for cutoff; priced at viscous length scale. -/
structure Pool.FinalJets (f : Pool) (p : TierBudgets) (k : ℕ) (u t : ℝ) (B : R3 → ℝ) : Prop where
  impulse : JetBoundOn (4 * (k + 100)) 1 p.V⁻¹ (f.m u t) univ (p.tierBudget 176000)
  vortex : JetBoundOn (4 * (k + 100)) 1 p.V⁻¹ (f.w u t) univ (p.tierBudget 176000)
  scalar : JetBoundOn (4 * (k + 100)) 1 p.V⁻¹ B univ (p.tierBudget 176000)
  gauge : JetBoundOn (4 * (k + 100)) 1 p.V⁻¹ (pot (dParam f.m u t) B) univ (p.tierBudget 176000)

/-- Gauge and tail estimates for Deep. Includes off-core price where T mask
(`tfire`) is low; factor needn't be small until depth well below `Rs`. -/
structure Pool.Ends (f : Pool) (d : Rigging) (k : ℕ) (u t : ℝ) (B : R3 → ℝ) :
    Prop extends f.Spool d.L u t B where
  global : ∀ x, f.Prices u t B x (d.R t) (d.p.tierBudget 176000)
  off : ∀ x, d.tfire t x ≤ 0.94 →
    f.Prices u t B x (d.R t) (d.p.tierBudget 176000 * (d.R t / d.p.Rs) ^ (0.20 : ℝ))
  final : t = d.f → f.FinalJets d.p k u t B

/-- Results through endpoint, including `visc` and weak moments for ascent output. -/
structure Tape.Late (f : Tape) (d : Rigging) (s : Scan) (k : ℕ) :
    Prop extends f.Driven d s where
  flows : f.Flows (complete d.p k) d.L (Icc release d.f)
  works : f.slowT.Works d.slowT f.toPool (complete d.p k) d.L d.H
    (Icc d.b d.f) d.litT
  size : f.slowT.Small (complete d.p k) (Icc d.b d.f) d.litT (d.p.tierBudget 176000)
  light : f.Light (complete d.p k) d.L d.R (Icc d.b d.f)
  ends : ∀ t ∈ d.plan.deep, ∀ u : ℝ, (complete d.p k).turns u →
    ∃ B, f.Ends d k u t B
  visc : f.viscous.Good d.p d.plan k s
  early : EarlyMoments d.p d.plan f.viscous.base
  early_tangent : EarlyMoments d.p d.plan f.viscous.δ

/-! ## Euler comparison

Analogous scan (with `EulerData`), plus launch estimates as input; no Purify,
Fast, Early or Reset. Start at `s`, in slow mode, chart T.
-/

/-- Base and tangent of a line of launched impulses (physical coordinates). -/
structure Plane where
  m : R3 → R3
  δ : R3 → R3

/-- Launch. -/
def Plane.atParam (q : Plane) (u : ℝ) := q.m + u • q.δ

/-- Launch estimates. At parameter zero require planar form in T labels
(not specifying the scalar here). -/
structure Plane.Good (q : Plane) (d : Rigging) (k : ℕ) : Prop where
  reg (u : ℝ) (hu : |u| ≤ 1) : IsPer d.L (q.atParam u)
  bound (u : ℝ) (hu : |u| ≤ 1) :
    JetBoundOn (200 * (k + 100)) 1 1 (q.atParam u) univ (d.p.tierBudget 269000)
  size (u : ℝ) (hu : |u| ≤ 1) (x : R3) :
    ‖q.atParam u x‖ ≤ d.p.tierBudget 175000 / (d.R d.s) ^ 2 ∧
    ‖curl (q.atParam u) x‖ ≤ d.p.tierBudget 175000 / d.R d.s
  support (u : ℝ) (hu : |u| ≤ 1) : ∀ x : R3, d.tfire d.s x < 1 → q.atParam u x = 0
  plane : ∀ x ∈ d.T.dom, ∃ z : ℝ,
    transp (fderiv ℝ (d.T.F d.s) x) (q.m (d.T.F d.s x)) = z • ez

/-- Inviscid; velocity tied to ambient part of input line. -/
structure Pool.Rivals (f : Pool) (d : Rigging) (s : Scan) : Prop where
  viscosity : f.ν = 0
  velocity (u : ℝ) : f.v u = induced d.L ((s.pt u).ambient d.plan) (f.w u)

/-- Euler record; includes a particular scalar gauge at parameter zero. -/
structure Rival extends Pool where
  plot : Plot
  B : ℝ → R3 → ℝ

/-- Gradient of (locally) advected longitude, in physical components; evaluated via flat label. -/
def rod (d : Rigging) (g : Plot) (t : ℝ) (x : R3) :=
  transp (fderiv ℝ (d.T.F t) x).inverse ez + grad (g.ℓ 0 t) (d.T.F t x)

namespace Rival

/-- Canonical variation potential. -/
def π (f : Rival) (t : ℝ) := pot (dParam f.m 0 t) (f.B t)

/-- Adequacy as Euler competitor. In particular `π` obeys the forced impulse equation.
`identity` relates its scalar gauge to longitude variation; this is important when
comparing in moving coordinates. -/
structure Good (f : Rival) (q : Plane) (d : Rigging) (s : Scan) (k : ℕ) :
    Prop extends f.Rivals d s where
  flows : f.Flows (euler d.p k) d.L d.plan.deep
  initial (u : ℝ) : f.m u d.s = q.atParam u
  lon_start (u : ℝ) : f.plot.ℓ u d.s = 0
  works : f.plot.Works d.slowT f.toPool (euler d.p k) d.L d.H d.plan.deep d.litT
  size : f.plot.Small (euler d.p k) d.plan.deep d.litT (d.p.tierBudget 176000)
  light : f.Light (euler d.p k) d.L d.R d.plan.deep
  support (u : ℝ) (hu : |u| ≤ 1) : ∀ t ∈ d.plan.deep, ∀ x, d.tfire t x ≤ 0.995 →
    f.m u t x = 0 ∧ f.π t x = 0 ∧ f.B t x = 0
  passenger : Passenger d.p d.plan (f.v 0)
  spool : ∀ t ∈ d.plan.deep, f.Spool d.L 0 t (f.B t)
  prices : ∀ t ∈ d.plan.deep, ∀ x,
    f.Prices 0 t (f.B t) x (d.R t) (d.p.tierBudget 176000)
  lon_eq : ∃ b, Passive 0 (f.v 0) b (f.plot.ℓ 0) d.plan.deep ∧
    ∀ t ∈ d.plan.deep, ∀ x ∈ d.litT,
      b t (d.T.F t x) =
        - ((fderiv ℝ (d.T.F t) x).inverse ((f.v 0 t - d.H t) (d.T.F t x))) 2
  reg : CxPer (↑k + 3) d.L f.π d.plan.deep
  start : f.π d.s = q.δ
  eqn : Impulses 0 (f.v 0)
    (fun t x => cross (induced d.L s.tan.w (dParam f.w 0) t x) (f.w 0 t x))
    f.π d.plan.deep
  identity : ∀ t ∈ d.plan.deep, ∀ x ∈ d.litT, let y := d.T.F t x
    dParam f.plot.ℓ 0 t y • f.m 0 t y + f.B t y • rod d f.plot t x = 0

end Rival

end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
