module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Plant
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Needle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.Screen
public import OAI.Analysis.Fourier.RectangularTorus.Integral

/-!
# Paper III: Persistence under viscous preparation

The real stage statement. One choice of geometry, one choice of knobs,
one Ascent (Paper I preparation), one nominal movie, for all challenges.
See also the paired statement for **calibration**, involving the field
of scales (`Extract`).

This uses (see `Plant`, `D`, `Experiment`):

* a panel for preparing the slot;
* `Rig.s`, `Rig.f` for nominal **data**, with accuracy specified in
  `ChamberPersistence.Reference`;
* `ChamberPersistence.Persistent` and `ChamberPersistence.Ticketed` for the allowed preparations,
  entry enrollment, persistent solutions, variation bounds through
  second order and unit comparison with the inviscid response model;
* `Rig.B` for the experiment geometry **and prepared data**;
* linearized pressure-response results formulated with the actual
  reading operators to be used in experiments;
* `Rig.Factory` collecting these conclusions.

All through the **closed** end time.

The real conclusions here (`Manufactures`, `Exhibits`) are to hold for
sufficiently separated parameters; see `allocation` (choosing parameters
early preserves the full generality of experimental requests) and
`for_experiments` (autonomous experimental statement).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalControl
open Analysis.AsymptoticField Set Experiment ChamberPackets Chamber
open scoped FastVector ContDiff

/-! ## Getting real preparations to the slot -/

namespace Preparation

open LayerGeneration VortexLayer

variable (b : LayerGeneration.TierBudgets) (P : Plan)

/-- A convenient memory hypothesis for the canonical visits. -/
structure Sound (D : Design) (f : VortexLayer.Target) (m : R3 → R3) : Prop where
  mem : D.Reads b P.L f m
  per : SpatiallyPeriodic ∞ P.L m
  price : JetBoundOn (LayerGeneration.high 500) 1 1 m univ b.crude
  quiet (y) : y ∈ cube 0 P.L → b.seat ≤ ‖y‖ → curl m y = 0

def scan (sky : ℝ → R3 → R3) (f g : VortexLayer.Target) (m n : R3 → R3) : Scan :=
  ⟨⟨f, 0, m, sky - P.H, 0⟩, ⟨g, 0, n, 0, 0⟩⟩

def echo (f g : VortexLayer.Target) : Scan :=
  ⟨⟨f, 0, 0, 0, 0⟩, ⟨g, 0, 0, 0, 0⟩⟩

variable {p : ChamberPackets.CostBounds} (c : Camera p)

/-- Extra chord hypotheses to land an actual preparation at the slot.
In addition to spatial smoothness of memory and of the full
imposed atmosphere (including the error input), we make an initial
localization assumption (e.g., the curl vanishes outside). -/
def OnChord (s : Scan) : Prop :=
  ∀ r : ℝ, |r| ≤ 1 →
    SpatiallyPeriodic ∞ P.L (s.pt r).m ∧
    CxRPer ∞ P.L ((s.pt r).ambient P + (s.pt r).e) P.I ∧
    ∀ y ∈ cube 0 P.L, 1.60 * c.radius ≤ ‖y‖ →
      ‖curl (s.pt r).m y‖ ≤ Real.exp (-(b.V ^ (0.0144 : ℝ)))

def action (d : LayerGeneration.Input) : Load :=
  .mk (fun _ => d.ν b) 1 (d.ambient P + d.e)

/-- Extra facts about the endpoint of the preparation. -/
structure Slip (s : Scan) (C : Viscous) : Prop where
  tail : Entry.ScanTail c P C
  mean : perAvg P.L (C.base P.f) = 0
  mean₁ : perAvg P.L (C.δ P.f) = 0
  base : C.base P.f = (action b P s.base).run P.L start (curl s.base.m) P.f
  dark : curl s.tan.m = 0 → s.tan.ζ = 0 → s.tan.w + s.tan.e = 0 → C.δ P.f = 0

/-- More generally than canonical visits:

1. The given sky (the imposed atmosphere, during the preparation)
   and slot are good for launching `Sound` chords, with an echo priced
   at `ε`.
2. Any good Exhibit with an OK scan satisfying `OnChord` has the
   Paper III entrance localization (in particular for the physical
   variations). For
   this to give a Guest, use an Exhibit with echo with
   `Entry.Limit`, at the rate of the call in question; see
   `Entry.Glass.of_good`. For use in a booking the other hypotheses
   there of course apply. -/
structure Hall (sky : ℝ → R3 → R3) : Prop where
  launch : ∃ ε, Entry.Limit p (p.small 969) ε ∧
    ∀ Λ D f g m n,
      (∀ r : ℝ, |r| ≤ 1 →
        TargetOK b P Λ 500 (f + r • g) ∧ Sound b P D (f + r • g) (m + r • n)) →
      (scan P sky f g m n).OK b P Λ 500 D ∧
      OnChord b P c (scan P sky f g m n) ∧
      Echo b P Λ 500 (scan P sky f g m n) (echo f g) ε
  land : ∀ {Λ D s C}, Scan.OK s b P Λ 500 D → OnChord b P c s →
    Viscous.Good C b P 500 s → Slip b P c s C

end Preparation

namespace Rig
variable [Params]
variable {u : Index} (R : Rig u)

/-! ## The preparation slot -/

abbrev accepts (k : ChamberPersistence.Booking) :=
  k.OK R.panel.b R.panel.P R.panel.Λ R.c (R.panel.profile R.panel.base)

/-- Unit visit for pressure comparison. The Echo base loads the nominal profile;
`r` times Echo tangent loads the requested knob profile. Recall the Echo/Scan
hypotheses: these are **comparisons** (e.g., actual loading need not be exact).
We have not fixed choice of Guest or of booking.
-/
structure Visit (z : R.panel.Knob) (k : ChamberPersistence.Booking) (r : ℝ) : Prop where
  base : R.accepts k
  size : |r| ≤ u.P 856
  nonzero : r ≠ 0
  profile : r • VortexLayer.profile R.panel.Λ k.echo.tan.f = R.panel.profile z
  calm : ∀ t ∈ R.panel.P.deep, k.echo.tan.w t = 0

section
open LayerGeneration VortexLayer

/-- Prepare under nominal atmosphere and viscosity, fixed through first
variation. This is enough to actually realize the actuator knobs in
the claims below. -/
def Fixed (b : Scan) : Prop :=
  ∀ i : ℝ, (b.pt i).ν R.panel.b = R.B.ν ∧
    (b.pt i).ambient R.panel.P + (b.pt i).e = R.s.H

/-- Preparation geography and controls. In particular:

* We use genuine Twin geometry for the deep unwinding.
* The *reference* velocity `R.panel.P.H` seen in the layer
  costs almost nothing **relative to** the deployed harmonic pulses,
  and agrees exactly with a tether's velocity on a collar.
* The actual imposed atmosphere `R.s.H` for the canonical
  visits is the pulse train through the preparation.
-/
def Unwinds : Prop :=
  ∃ (n : Needle) (m : Motion), n.p = R.panel.b ∧ n.OK ∧ n.Relates m R.panel.P ∧
    Aperture n.p n.booth ∧ n.booth.ε ≤ (u.bank.big 5000)⁻¹ ∧
    ∃ v w, n.budget.PaidBy LayerGeneration.start R.panel.P.f v w ∧
      EqOn R.panel.P.H (fun t => periodize n.L (v t)) R.panel.P.I ∧
      EqOn R.s.H (fun t => periodize n.L (w t)) R.panel.P.I

/-- Extra credentials on top of `Visit` to really run the preparation. -/
structure Realized (d : Design) (k : ChamberPersistence.Booking) : Prop where
  scan : k.scan.OK R.panel.b R.panel.P R.panel.Λ 500 d
  chord : Preparation.OnChord R.panel.b R.panel.P R.c k.scan
  goods : k.x.Good R.panel.b R.panel.P R.panel.Λ 500 k.scan k.echo k.ε

abbrev Memory := VortexLayer.Target →ᵃ[ℝ] (R3 → R3)

structure Album (d : Design) (A : Memory) : Prop where
  supplies : d.Supplies R.panel.b R.panel.P R.panel.Λ 500
  sound : ∀ f, TargetOK R.panel.b R.panel.P R.panel.Λ 500 f →
    Preparation.Sound R.panel.b R.panel.P d f (A f)

/-- Canonical preparation: straight memory chord from a common base,
even from a common affine memory writer on targets. In both actual
and echo the targets are the panel targets. -/
def Matched (A : Memory) (z : R.panel.Knob) (k : ChamberPersistence.Booking) : Prop :=
  let f := R.panel.target R.panel.base
  let g := R.panel.target z
  k.scan = Preparation.scan R.panel.P R.s.H f g (A f) (A.linear g) ∧
    k.echo = Preparation.echo f g

/-- An actuator direction's preparation, here taken with parameter
`r = 1` in the `Visit` condition even if the knob is very large.

* The `Visit` is for use in `Pressure`; the `base` and `seed`
  clauses allow in particular direct-chamber launches in the direction
  of this variation.
* The `Realized` clause makes this an actual preparation, with
  actual parameter derivative. In particular `OnChord`: in addition
  to spatial smoothness we have a small initial memory curl out past
  `1.60 * radius` (in the center cube). (With `Matched` and `Album` even exact silence of the curl
  from radius `seat`: `Scan.OK` guarantees validity of the targets on
  the whole chord so the `Album.sound` criterion applies.)

See `Visits` for more on construction. -/
structure Receipt (d : Design) (A : Memory) (z : R.panel.Knob)
    (k : ChamberPersistence.Booking) : Prop where
  visit : R.Visit z k 1
  realized : R.Realized d k
  matched : R.Matched A z k
  fixed : R.Fixed k.scan
  base : (ChamberPersistence.launch R.s k).u = R.omega
  seed : R.B.Seed (ChamberPersistence.launch R.s k).v
  dark : z = 0 → (ChamberPersistence.launch R.s k).v = 0

/-- Credentials and canonical Guests including remaining panel freedom. -/
structure Slots : Prop where
  unwinding : R.Unwinds
  radius : R.c.radius = R.panel.b.tierBudget 72000
  pins : Pinned u.T R.panel.b
  ascent : R.panel.P.Ready R.panel.b 500
  palette : Palette R.panel.b R.panel.Λ
  base : ‖R.panel.base‖ ≤ 1
  seed : R.B.Seed R.omega
  hall : Preparation.Hall R.panel.b R.panel.P R.c R.s.H
  available : ∃ d A, R.Album d A ∧
    ∀ z, ‖z‖ ≤ u.P 856 → ∃ k, R.Receipt d A z k

end

/-! ## Linearized pressure response -/

/-- Self-induced model velocity for the given launch and wind. -/
def self (π : VF) (h : VX.Field) : VX.Field :=
  ChamberPersistence.selfField R.s.L
    (ChamberPersistence.wave R.s R.f (ChamberPersistence.model R.c R.f π h))

structure Pressure : Prop where
  quiet {g} : R.Inputs g → R.QuietLP g
  actuate {β} : Target u β →
    ∃ z, ‖z‖ ≤ 1 ∧ (β = 0 → z = 0) ∧
      ∀ k r, R.Visit z k r →
        ∃ π, ChamberPersistence.Qualified R.s R.c R.f k r π ∧ (β = 0 → π = 0) ∧
          ∀ g, R.Inputs g → R.Score β g (R.self π (R.wind g))

/-- Readings in persistence comparisons survive viscosity.
In particular: for *any* invocation of `ChamberPersistence.Persistent.solve` with
`ChamberPersistence.Pairs` with impulse `π` from `actuate` (visiting-launch case or
otherwise), and `ChamberPersistence.Target` with model wind as there,
the readings estimated in `Score` change by at most
`(u.bank.small 990)⁻¹` in passing from model to **actual variation**.
-/
def Audible : Prop :=
  ∀ l q d, ChamberPersistence.Admits R.s R.c R.f l → ChamberPersistence.Registered R.s R.c R.f q d →
  ∀ n, ChamberPersistence.Reel R.s l d n → ChamberPersistence.Captures R.s R.c R.f l n →
    ChamberPersistence.Reads R.s R.c R.f l q n →
    (R.B.Leak n.w (u.bank.small 990)⁻¹ ∧ R.B.Leak n.w₁ (u.bank.small 990)⁻¹) ∧
    ∀ r π h, ChamberPersistence.Pairs R.c q r π → ChamberPersistence.Target R.s R.c R.f (r • l.A₁) h →
      R.Close (ChamberPersistence.selfField R.s.L (r • n.w₁)) (R.self π h)

/-- We measure moment discrepancy in sup and Lipschitz seminorm, in parent time. -/
def SmallLip {E : Type*} [NormedAddCommGroup E] (I : Set ℝ) (ε : ℝ) (g : ℝ → E) : Prop :=
  (∀ t ∈ I, ‖g t‖ ≤ ε) ∧ ∀ t ∈ I, ∀ s ∈ I, ‖g t - g s‖ ≤ ε * |t - s|

/-- Compare via the moment discrepancy on vorticity measured by `Probe`.
`C` is a fee for taking the particular reading.
-/
structure Measured (s : VX.Schedule) (I : Set ℝ) (C : ℝ) (v : VX.Field)
    {E : Type*} [NormedAddCommGroup E] (r : ℝ → E) : Prop where
  size : ∀ t ∈ I, ∃ φ, ChamberPersistence.Probe s φ ∧
    ‖r t‖ = C * samplePair s.L (v t) (φ t)
  variation : ∀ t ∈ I, ∀ u ∈ I, ∃ φ, ChamberPersistence.Probe s φ ∧
    ‖r t - r u‖ = C * (samplePair s.L (v t) (φ t) - samplePair s.L (v u) (φ u))

omit [Params] in
lemma Measured.smallLip {s : VX.Schedule} {I C v} {E : Type*} [NormedAddCommGroup E]
    {r : ℝ → E} (m : Measured s I C v r) (hs : I ⊆ s.I) (hc : 0 ≤ C)
    {δ : ℝ} (h : ChamberPersistence.Tracks s v δ) :
    SmallLip I (C * δ) r := by
  constructor
  · intro t ht
    obtain ⟨φ, hp, e⟩ := m.size t ht
    rw [e]
    exact mul_le_mul_of_nonneg_left (le_of_abs_le (h.size _ hp t (hs ht))) hc
  · intro t ht u hu
    obtain ⟨φ, hp, e⟩ := m.variation t ht u hu
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_of_abs_le (h.lip _ hp t (hs ht) u (hs hu))) hc

/-- Smooth pressure readings on the self-induced velocities. In
particular, for comparisons via `Tracks` (persistence, calibration),
the errors are small including in Lipschitz (`Measured.smallLip`).
The fields need not themselves be periodic.
Here the inward reading is the fitted version (no pointwise center reading).
-/
def Moments : Prop :=
  ∀ {w z : VX.Field}, (∀ t ∈ R.s.I, Continuous (w t)) →
    (∀ t ∈ R.s.I, Continuous (z t)) →
    let v := ChamberPersistence.selfField R.s.L w
    let v' := ChamberPersistence.selfField R.s.L z
    Measured R.s R.B.obs (u.P 900) (w - z) (R.inward v false - R.inward v' false) ∧
    Measured R.s R.s.I (u.P 900) (w - z) (R.outward v - R.outward v')

/-! ## The factory -/

def loads (g : ℝ → Ports₂) : VX.Loadout :=
  ⟨.mk (fun _ => R.B.ν) 1 R.H, .mk 0 0 (R.wind g), 0⟩

/-- Baseline incident as extensions of smooth coefficient lines. We
use the following two-aperture version of §RW.e for early times.

Use the same fixed, solenoidal, linear extensions throughout: the two
duct ports (regular and exterior), and additionally a narrow regular
port (normalized at √Rc). The extension is linear on this
*triple* of coefficients — we don't require it to factor through
summing the regular fields. While both expansions can be used,
both extensions agree with their polynomial near the workspace
(with buffers: see also `Wide`, `Room` and `Setup`).

From observation start, the third port is silent. Thus for the entire
interval with disturbances in the cancellation and transmission
theorem, the **single** operator `duct` deals with both nominal and
disturbance. -/
def Tapered : Prop :=
  ∃ (narrow : Port →ₗ[ℝ] VF) (g : ℝ → Port × Ports₂),
    (∀ h, SpatiallyPeriodic ∞ R.s.L (narrow h) ∧ coordDivergence (narrow h) = 0) ∧
    ContDiff ℝ ∞ g ∧
    ∀ t ∈ R.s.I,
      R.H t = narrow (g t).1 + R.duct t (g t).2 ∧
      (1 ≤ t → (g t).1 = 0) ∧
      (t < 1 → (g t).2.2 = 0) ∧
      ((g t).1 ≠ 0 → ∀ h, ∀ y ∈ R.region t, ∀ x, dist x y ≤ (u.P 556)⁻¹ →
        narrow h x = h.eval ((u.T ^ (Ex.Rc / 2))⁻¹ • x))

/-- The experiment loads are available as a particular case. Thus
`wind` in `Pressure` is always a permitted model wind.
-/
structure Climate : Prop where
  setup : R.B.Setup u.old
  wide : R.Wide
  tapered : R.Tapered
  dawn : ∀ t ≤ R.s.a, R.H t = R.s.H t
  permitted {g} : R.Inputs g →
    ChamberPersistence.Admits R.s R.c R.f (R.loads g) ∧
    ChamberPersistence.Target R.s R.c R.f (R.loads g).A₁ (R.wind g)
  /-- The spatial jet bound for the duct is proportional to the norm of its input. -/
  duct_jet_bound (t g k) : JetBoundOn k 2 (u.P 510)⁻¹ (R.duct t g) univ (u.P 550 * ‖g‖)
  /-- The ambient velocity differs from the reference velocity by at most the indicated
  Gevrey norm throughout the scheduled interval. -/
  gevreyBound_wind_error : ChamberPersistence.GevreyBound (u.P 510) R.s (R.H - R.s.H) (u.P 1002)⁻¹

abbrev tickets :=
  ChamberPersistence.Ticketed R.s R.c R.f R.panel.b R.panel.P R.panel.Λ (R.panel.profile R.panel.base)

def pulses := R.B.Pulses (u.F ^ (-0.99 : ℝ))

structure Factory : Prop where
  rates : u.bank.Ready
  persistent : ChamberPersistence.Persistent R.s R.c R.f
  ticketed : R.tickets
  slots : R.Slots
  room : R.Room
  windows : u.Windows
  climate : R.Climate
  pressure : R.Pressure
  audible : R.Audible
  moments : R.Moments

lemma Factory.pulses {R : Rig u} (h : R.Factory) : R.pulses :=
  h.windows.duration.mono u.tags_subset_padded le_rfl

end Rig

/-! ## Conclusions on the reals -/

open Filter PressureFeedback PhysicalTransfer

/-- Manufactures factories, for every choice of mesh tweak. -/
def Manufactures [Params] : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ u : PhysicalTransfer.Regime, u.n = n ∧
    ∀ bonus, ∃ R : Rig ⟨u, bonus⟩, R.Factory

/-- At each sufficiently large slot ratio, choose a mesh supporting a factory.
Every rig on that mesh satisfying `P` can perform both experiments on the given tests. -/
def ExhibitsFor [p : Params] (P : ∀ {u : Index}, Rig u → Prop) : Prop :=
  ∀ d ≤ degree, ∀ b ∈ Ioc 0 (p.B 570),
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (β : F →ₗ[ℝ] ℝ → VJet d), (∀ z, Signal (β z)) →
  ∀ (m : ℕ) (μ : Fin m → Test d),
    (∀ i, (μ i).Finite) → LinearIndependent ℝ μ →
  ∀ᶠ n : ℕ in atTop, ∃ u : Index, u.n = n ∧
    (∃ R : Rig u, R.Factory) ∧
    ∀ R : Rig u, P R →
      (R.B.restrict d).Performs (u.P 557) (u.n ^ (-b)) β μ

/-- Success for any factory on the chosen mesh. This includes factories produced
along a scale sequence using those meshes. -/
def Exhibits [Params] : Prop := ExhibitsFor (fun R => R.Factory)

/-! ### Allocation order -/

/-- From any eventual conclusion here (e.g., the **whole** prepared
result) keep one fixed choice of all parameters before priority 570
that suffices for *every* finite-degree and accuracy request, by
choosing just later parameters. -/
theorem allocation {P : Params → Prop} (h : ∀ᶠ p in separated, P p) :
    ∃ a : Params, ∀ (d : ℕ) (b : ℝ),
      ∃ p : Params, p.cut 570 = a ∧ d ≤ p.K 1070 ∧ b ≤ p.B 570 ∧ P p := by
  by_contra! bad
  choose d b fail using bad
  have db : Earlier 1070 (fun p => d (p.cut 570)) := by
    intro a a' e
    have g : Params.Agree 570 a a' := fun r hr => e r (hr.trans (by norm_num))
    exact congrArg d g.cut_eq
  have bb : Earlier 570 (fun p => b (p.cut 570)) :=
    fun _ _ e => congrArg b e.cut_eq
  obtain ⟨p, dp, bp, hp⟩ := (db.eventually_lt_K.and (bb.eventually_lt_B.and h)).exists
  exact fail _ p rfl dp.le bp.le hp

private theorem N_pos : 0 < Ex.N := by norm_num [Ex.N]

private theorem regime_power (u : PhysicalTransfer.Regime) (x : ℝ) :
    u.n ^ (x / Ex.N) = u.T ^ x := by
  rw [Regime.n, ← Real.rpow_mul u.T_pos.le]
  congr 1
  field_simp [N_pos.ne']

/-- Forgetting the preparation and just keeping the experimental
conclusions. See also `ExperimentResults`. -/
theorem for_experiments (h : ∀ᶠ p in separated, @Exhibits p) : ExperimentResults := by
  obtain ⟨a, claim⟩ := allocation h
  refine ⟨a.B 557 / Ex.N, div_pos (a.B_pos _) N_pos, ?_⟩
  intro d b bpos F _ _ _ β sig m μ finite independent
  obtain ⟨p, rfl, hd, hb, hp⟩ := claim d b
  have ap : Ex.ap ∈ Ioo (0 : ℝ) 1 := by
    have : 2 ≤ p.B 220 := by simp [Params.B, Params.K]
    exact ⟨p.S_pos _, inv_lt_one_of_one_lt₀ (one_lt_two.trans_le this)⟩
  refine ⟨p.B 1000 / Ex.N, Ex.ap, div_pos (p.B_pos _) N_pos, ap, ?_⟩
  filter_upwards [hp d hd b ⟨bpos, hb⟩ F β sig m μ finite independent]
  rintro n ⟨u, ratio, ⟨R, f⟩, showtime⟩
  have hcost : (p.cut 570).B 557 = p.B 557 := by
    unfold Params.B Params.K
    rw [(p.agree_cut 570) 557 (by norm_num)]
  rw [hcost]
  refine ⟨R.B.restrict d, ratio, ?_, ?_, ?_⟩
  · change (u.T ^ p.B 1000)⁻¹ ^ 2 = u.n ^ (-2 * (p.B 1000 / Ex.N))
    rw [mul_comm (-2 : ℝ), Real.rpow_mul u.n_pos.le, regime_power]
    have ht := Real.rpow_nonneg u.T_pos.le (p.B 1000)
    rw [Real.rpow_neg ht, Real.rpow_two, inv_pow]
  · change u.T ^ (Ex.N * Ex.ap) = (u.T ^ Ex.N) ^ Ex.ap
    exact Real.rpow_mul u.T_pos.le _ _
  · change Bench.Performs _ (u.n ^ _) _ _ _
    rw [regime_power]
    exact showtime R f

end PressureFeedback.LocalControl

namespace PressureFeedback.Experiment
open LocalControl Analysis.AsymptoticField

/-- Experiment application of pressure and persistence: choose mesh tweak
once the experimental requests are known. -/
class Endpoint : Prop where
  endgame [p : Params] [Separated p] : Manufactures → Exhibits

end PressureFeedback.Experiment

end

end OAI.MathematicalPhysics.NavierStokes
