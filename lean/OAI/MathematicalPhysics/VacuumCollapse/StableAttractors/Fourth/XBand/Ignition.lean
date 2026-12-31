module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand.Bills
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroAdmitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeatherAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthPathHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.PathStepBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Transit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthRunCut
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunRead
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand.Charts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorSingle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# Ignition: clear patches of EXBand

Two patch steps in the claim reduction (`Bills`): inlet and clear.

We start clear of rulings. Highlights in proof order:
1. Route: geometry and budget for propagation (`Ramp`, `choose_ramp`).
2. Fuel: payment by propagation (`trail_pay`, `Ramp.credit`).
3. Ignition: launch and payment (`Spark`, `ignite`, `Spark.full`);
   support and cutoff (`minimum`, `Map.ends`, `Spark.short`).
The launch supplies the seams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand

set_option autoImplicit false

noncomputable section

open scoped Dominance Epoch Price VDom VPrice
open Ep Cyl ER
open Run
open scoped Accelerate FastAdditive

/-!
## Route: propagation route and budget

Find a ramp for issuing from a clear seam. For a seam clear of
the inlet too, propagation along **all** possible runs is safe,
and pays its way on any terminals that could affect our equation.
-/

section Route

section
variable [Epoch]

@[price_unfold] def cap := coin 60

abbrev Seam [Cur] (s : Side) := Atom s.region .red

abbrev Trip [Cur] (s : Side) := Input s.region .red

/-- The seam frequency/position requirements. -/
structure GoodSeam (s : Side) (c : Clock) (x : ℋ (X 4)) (j : ℋ (Seam s)) : Prop where
  start : Ev j.Start
  freq : Ev (K.val ^ s.region.base ≤ j.M ∧ j.M ≤ K.val ^ coin 50)
  near : Ev (dist j.pt x ≤ √c.d)

theorem GoodSeam.bounds {s : Side} {c : Clock} {x : ℋ (X 4)} {j : ℋ (Seam s)}
    (g : GoodSeam s c x j) : K.Lo s.region.base j.M ∧ K.Bd (coin 50) j.M := by
  refine ⟨.of_ge ?_, .of_le ?_⟩
  · exact g.freq.mono fun f => f.1.trans (le_abs_self _)
  · evt [g.freq] with f
    rw [Real.norm_of_nonneg ((Real.rpow_pos_of_pos K.pos _).le.trans f.1)]
    exact f.2

/-- Envelope for the step weight at a reached node. -/
def cost [Cur] (s : Side) (I : Trip s) (p : Point) : ℝ :=
  Real.exp (Shape.red.rate s.region * (p.node.t - I.start.s)) *
    K.val ^ (Run.fee * (a + cap) - spillGain * p.l)

/-- Support and cost control for any run from a seam input. -/
structure Trail (s : Side) (c : Clock) (I : ℋ (Trip s)) : Prop where
  valid : Input.Valid c (stepReach c s.region) cap I
  duration : K.Bd (coin 221) (Real.exp
    (max (Shape.red.rate s.region) 0 * (I.steps * (3*c.d/2))))
  budget (p : ℋ Point) : Ev (I.Reaches c.d (stepReach c s.region) p) →
    K.Bd (coin 61) (cost s I p)
  position (p : ℋ Point) (y : ℋ (X 4)) :
    Ev (I.Reaches c.d (stepReach c s.region) p) → Ev (dist y p.node.pt ≤ √c.d) →
      LocalHit s y
  exit (p : ℋ Point) (y : ℋ (X 4)) :
    Ev (I.Reaches c.d (stepReach c s.region) p) → Ev (¬I.Can p) →
      Ev (dist y p.node.pt ≤ √c.d) → Ev (y ∈ zone s) →
        K.Bd (-coin 219) (cost s I p)

structure Pad (s : Side) (x : ℋ (X 4)) (c : Clock) : Prop extends Base s x where
  good : c.Good s.region
  ready : Ev (∀ y, dist y x ≤ √c.d → y ∈ gate s ∧ s.region.safeAt c.δ y ∧
    s.region.actual y = s.region.host y ∧
    (0 : Coupler .red).op s.region y = (0 : Coupler .red).back s.region y)
  clear (y : ℋ (X 4)) : Ev (dist y x ≤ √c.d) → Clear s y
  lit : Lit s x → ∀ y : ℋ (X 4), Ev (dist y x ≤ √c.d) →
    Ev (3 ≤ startX s y) ∧ Lit s y
  dim : ¬ Lit s x → Ev (∀ y, dist y x ≤ √c.d → startX s y ∈ Set.Icc 2 4)

/-- A ramp has a cleared launch facet (pad), and, if away from
the inlet, safe onward propagation routes. -/
structure Ramp (s : Side) (x : ℋ (X 4)) (c : Clock) : Prop extends Pad s x c where
  trail : Lit s x → ∀ j : ℋ (Seam s), GoodSeam s c x j →
    ∃ I : ℋ (Trip s), Ev (I.start = j) ∧ Trail s c I

end

epoch_bundle Streets where
  ready := Transit.ready
  step := envelope
  station := station_good
  rates := Scan.rates

section
variable [Epoch]

def spill := Epoch.num 150_000_000

def steps [Cur] (c : Clock) :=
  ⌈2 * (coin 220 * Real.log K.val) * c.D.val⌉₊

def accept [Cur] (s : Side) (c : Clock) :=
  zoneX s (3 + c.δ) (macroX / 4)

def board [Cur] (s : Side) (c : Clock) (j : Seam s) : Trip s where
  start := j
  accept p := p.pt ∈ accept s c
  steps := steps c
  spills := spill

variable {s : Side}

/-- After the geometric step; protected-path estimates not used yet. -/
structure Ticket (s : Side) (x : ℋ (X 4)) (c : Clock) (I : ℋ (Trip s)) : Prop where
  seam : GoodSeam s c x I.start
  ok : Ev I.start.node.ok
  away : Ev (Away s.region.rulings c.δ I.start.pt)
  length : Ev ((I.steps : ℝ) ≤ c.D.val ^ 2)
  stops : Ev (I.steps = steps c ∧ I.spills = spill)
  safe : Ev (∀ p, I.Reaches c.d (stepReach c s.region) p → s.region.safeAt c.δ p.node.pt)
  start : Ev (∀ p, I.Reaches c.d (stepReach c s.region) p →
    ∀ y, dist y p.node.pt ≤ √c.d → 3 ≤ startX s y)
  exit : Ev (∀ p, I.Reaches c.d (stepReach c s.region) p →
    ∀ y, dist y p.node.pt ≤ √c.d → y ∈ zone s → I.accept p.node)

/-! ### Choose a spatial margin -/

open Scan Set

section
variable [Cur]

/-- Conditions at the launch center x. -/
structure Pocket (s : Side) (x : X 4) (C δ : ℝ) (lit : Prop) : Prop extends Map C where
  pos : 0 < δ
  factor : XBand.factor C * δ ≤ macroX / 100
  center : x ∈ zone s
  clear : Away s.region.rulings (2 * δ) x
  lit_lo : lit → 3 + 2*δ ≤ startX s x
  dim : ¬ lit → startX s x ∈ Icc 3 3.5

end

variable {x : ℋ (X 4)}

theorem pocket [Air] [Ladder] (hx : Base s x) (h : Clear s x) :
    ∃ (C : ℝ) (δ : ℋ ℝ), Margin δ ∧ Ev (Pocket s x C δ (Lit s x)) := by
  obtain ⟨C, one, m⟩ := map_exists
  refine ⟨C, Transit.underspill (p := fun δ => Pocket s x C δ (Lit s x)) ?_⟩
  intro δ pos small
  have f : Ev (factor C * δ ≤ macroX/100) := by
    dominance only [factor_mag one, small, aperture.mag, aperture.pos]
  have cl : Ev (Away s.region.rulings (2*δ) x) := by
    simp only [Away, Ev.forall_iff, Ev.imp_iff]
    intro l hl t ht
    vdom [small, h l hl t ht]
  by_cases lit : Lit s x
  · have l : Ev (3 + 2*δ ≤ startX s x) := by
      unfold Lit at lit
      vdom [lit, small, hx.start]
    evt [m, pos, f, hx.zone, cl, l] with m pos f z cl l
    exact ⟨m, pos, f, z, cl, fun _ => l, fun hf => (hf lit).elim⟩
  · have d : Ev (startX s x ≤ 3.5) := by
      unfold Lit at lit
      vdom [lit]
    evt [m, pos, f, hx.zone, cl, d, hx.start] with m pos f z cl d lo
    exact ⟨m, pos, f, z, cl, fun hl => (lit hl).elim, fun _ => ⟨lo, d⟩⟩

/-! ### Motion

A step contains one or two glances (exact glides plus power
errors). Each glance advances the inlet marker, when near
the marker, proportionally to its duration up to power errors,
using the station metric glide, which is causal.
-/

section
variable [Cur]

/-- Scene motion along an exact glide, near any point with marker
near the inlet. -/
structure Ride (s : Side) (C B : ℝ) : Prop where
  motion {x : Node} : x.ok → ∀ t,
    dist x.pt (flow s.region.scene.g t x).pt ≤ B * |t - x.t|
  speed {x : Node} : x.ok → ∀ t,
    let f := fun u => startX s (flow s.region.scene.g u x).pt
    (flow s.region.scene.g t x).pt ∈ tube 1 → f t ∈ Icc 0.15 60 →
      DifferentiableAt ℝ f t ∧ C⁻¹ ≤ deriv f t
  pos : 0 < B

end

theorem ride [Streets] {C : ℝ} (s : Side) (m : Ev (Map C)) :
    ∃ B : ℝ, Ev (Ride s C B) := by
  obtain ⟨r, h⟩ := Streets.rates.reg s.region
  obtain ⟨B, pos, bd⟩ := flow_bound r
  refine ⟨B, ?_⟩
  evt [h, m, Streets.station] with h m st
  have wide : EqOn s.region.scene.g (station.G s) (tube 1) := by
    have ew : s.region.scene.g = station.wide s := by cases s <;> rfl
    rw [ew]
    have geo := st.bg.geometry.geo
    exact CoreModel.wide_eq (k := 4*cfg.M)
      (by push_cast; exact geo.good) geo.pos geo.periodic _
  refine ⟨fun ok t => Node.dist_pt_le_gap.trans (bd h ok t), ?_, pos⟩
  intro x ok t f mem inlet
  let q := fun r => (flow s.region.scene.g r x).pt
  let v := Ray.event 1 (Ray.rhs s.region.scene.g 0 t (flow s.region.scene.g t x).z)
  have gl := flows h ok t
  have dq : HasDerivAt q v t := gl.event_deriv
  have df : HasDerivAt f (fderiv ℝ (startX s) (q t) v) t :=
    ((m.start_reg s _ trivial).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dq
  rw [df.deriv]
  refine ⟨df.differentiableAt, (m.speed s (q t) (s.region.scene.g (q t)) v mem ?_
    gl.good.metric.eventually_temporal.self_of_nhds rfl (gl.good.future_base le_rfl)).start inlet⟩
  rw [wide (show q t ∈ tube 1 from mem), dist_self]
  positivity

section
variable [Cur]

/-- Conditions with propagation step fixed. -/
structure Course (s : Side) (x : X 4) (lit : Prop) (c : Clock) (C B E : ℝ) : Prop
    extends Pocket s x C c.δ lit where
  ride : Ride s C B
  tiny : XBand.factor C * √c.d ≤ c.δ
  err : XBand.factor C * ((B+2)*fuzz) ≤ C⁻¹ * c.d/100
  disp : E * c.d ≤ √c.d / 3
  envelope : ∀ b p q, stepReach c s.region b p q → Run.Sep c.d p.t q.t →
    Envelope c s.region E b p q

namespace Course
variable {x : X 4} {lit : Prop} {c : Clock} {C B E : ℝ} (h : Course s x lit c C B E)
include h

lemma small : c.δ ≤ macroX / 100 :=
  (le_mul_of_one_le_left h.pos.le h.factor_one).trans h.factor

lemma little : c.δ ≤ 0.01 := by price only [h.small, h.aperture]

lemma invC : 0 < C⁻¹ := inv_pos.mpr (zero_lt_one.trans_le h.one)

lemma step : √c.d ≤ c.δ :=
  (le_mul_of_one_le_left (Real.sqrt_nonneg _) h.factor_one).trans h.tiny

lemma shift {x y : X 4} (d : dist y x ≤ √c.d) :
    XBand.factor C * dist y x ≤ c.δ :=
  (mul_le_mul_of_nonneg_left d (zero_le_one.trans h.factor_one)).trans h.tiny

lemma jump {a b : Node} (d : dist a.pt b.pt ≤ (B+2)*fuzz) :
    C⁻¹ * (b.t - a.t) - C⁻¹ * c.d/50 ≤ startX s b.pt - startX s a.pt := by
  have factor := h.factor_one
  have bd := (mul_le_mul_of_nonneg_left d (zero_le_one.trans factor)).trans h.err
  have time : |b.t - a.t| ≤ dist a.pt b.pt := by
    rw [dist_comm]
    exact dist_le_pi_dist b.pt a.pt 0
  have dt := mul_le_mul_of_nonneg_left ((le_abs_self _).trans time) h.invC.le
  have hi := dt.trans (mul_le_mul_of_nonneg_right
    ((inv_le_one_of_one_le₀ h.one).trans factor) dist_nonneg)
  vprice [hi.trans bd, (h.start_factor s a.pt b.pt).trans bd]

lemma drift {x y : X 4} (ok : x ∈ accept s c) (d : dist y x ≤ √c.d) : y ∈ gate s := by
  apply h.transfer ok (h.shift d) <;> price only [h.small, h.aperture, h.positive]

/-- Start gain across a glide when near the start threshold.
Even (slightly) backwards glides cost little. -/
lemma glance {x : X 4} (ok : x ∈ accept s c) (low : startX s x ≤ 5) {a b : Node}
    (g : Glance s.region.scene E c.d fuzz a b) (near : dist a.pt x ≤ 2*√c.d/3) :
    C⁻¹ * (b.t - a.t) - C⁻¹ * c.d/50 ≤ startX s b.pt - startX s a.pt := by
  let q := fun t => (flow s.region.scene.g t a).pt
  let f := fun t => startX s (q t)
  have endpt : dist (q b.t) b.pt ≤ fuzz := Node.dist_pt_le_gap.trans g.gap
  rcases le_total b.t a.t with le | le
  · have short : dist a.pt (q b.t) ≤ B*fuzz :=
      (h.ride.motion g.left _).trans (mul_le_mul_of_nonneg_left
        (by price only [g.forward, le]) h.ride.pos.le)
    apply h.jump
    vprice [short, endpt]
  have df (t) (ht : t ∈ Icc a.t b.t) : DifferentiableAt ℝ f t ∧ C⁻¹ ≤ deriv f t := by
    have z : dist a.pt (q t) ≤ √c.d/3 :=
      Node.dist_pt_le_gap.trans ((g.path t (Icc_subset_uIcc ht)).trans h.disp)
    have d : dist (q t) x ≤ √c.d := by vprice [near, z]
    have loc := h.drift ok d
    have hi : startX s (q t) ≤ 60 := by
      vprice [low, h.start_factor s (q t) x, h.shift d, h.little]
    exact h.ride.speed g.left t loc.1 ⟨le_trans (by norm_num) loc.2.1, hi⟩
  have gain := (convex_Icc a.t b.t).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (df t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (df t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (df t (interior_subset ht)).2)
    _ (left_mem_Icc.mpr le) _ (right_mem_Icc.mpr le) le
  have cost := h.jump (b := b) (a := flow s.region.scene.g b.t a)
    (endpt.trans (by vprice [endpt, h.ride.pos]))
  have e : f a.t = startX s a.pt := by simp only [f, q, flow_refl]
  change C⁻¹ * (b.t - b.t) - _ ≤ _ - f b.t at cost
  price only [gain, cost, e]

lemma advance {b : Bool} {p q : Node} (ok : p.pt ∈ accept s c)
    (reach : stepReach c s.region b p q) (sep : Run.Sep c.d p.t q.t) :
    q.pt ∈ gate s ∧ 3 + c.δ ≤ startX s q.pt := by
  have e := h.envelope _ _ _ reach sep
  have d' : dist p.pt q.pt ≤ √c.d/3 := e.disp.trans h.disp
  have d : dist q.pt p.pt ≤ √c.d := by vprice [d']
  refine ⟨h.drift ok d, ?_⟩
  by_cases low : startX s p.pt ≤ 5
  case neg =>
    vprice [low, h.start_factor s q.pt p.pt, h.shift d, h.little]
  apply ok.2.1.trans
  have center : dist p.pt p.pt ≤ 2*√c.d/3 := by rw [dist_self]; positivity
  have gain := mul_le_mul_of_nonneg_left sep.1 h.invC.le
  have noneg := mul_nonneg h.invC.le c.pos.le
  rcases e.step with g | ⟨u, v, g, g', j, _⟩
  · price only [gain, noneg, h.glance ok low g center]
  · have near : dist v.pt p.pt ≤ 2*√c.d/3 := by
      vprice [d', g'.dist.trans h.disp]
    have jump := h.jump (j.trans (by vprice [j, h.ride.pos]))
    price only [gain, noneg, h.glance ok low g center, h.glance ok low g' near, jump]

lemma safe {y} (hy : y ∈ gate s) : s.region.safeAt c.δ y := by
  intro z d
  exact h.into_safe hy ((mul_le_mul_of_nonneg_left d (zero_le_one.trans h.factor_one)).trans
    (h.factor.trans (by price only [h.positive])))

lemma local_gate {y} (d : dist y x ≤ 2*c.δ) : y ∈ gate s := by
  apply h.into_gate (h.zone_center h.center)
  apply (mul_le_mul_of_nonneg_left d (zero_le_one.trans h.factor_one)).trans
  price only [h.factor, h.positive]

lemma launch_gate {y} (d : dist y x ≤ √c.d) : y ∈ gate s :=
  h.local_gate (d.trans (by price only [h.step, h.pos]))

lemma launch_clear {y} (d : dist y x ≤ √c.d) : Away s.region.rulings c.δ y := by
  intro l hl t ht
  vprice [d, h.step, h.clear l hl t ht]

lemma launch_lit (lo : lit) {y} (d : dist y x ≤ √c.d) :
    3 + c.δ ≤ startX s y := by
  vprice [h.lit_lo lo, h.start_factor s y x, h.shift d]

lemma launch_dim (lo : ¬ lit) {y} (d : dist y x ≤ √c.d) :
    startX s y ∈ Icc 2 4 := by
  constructor <;> vprice [(h.dim lo).1, (h.dim lo).2, h.little, h.start_factor s y x, h.shift d]

lemma trace (lo : lit) {j : Seam s} (near : dist j.pt x ≤ √c.d)
    (p : Point) (reach : (board s c j).Reaches c.d (stepReach c s.region) p) :
    s.region.safeAt c.δ p.node.pt ∧
    (∀ y, dist y p.node.pt ≤ √c.d → 3 ≤ startX s y) ∧
    (∀ y, dist y p.node.pt ≤ √c.d → y ∈ zone s → p.node.pt ∈ accept s c) := by
  obtain ⟨g, a⟩ : p.node.pt ∈ gate s ∧ 3 + c.δ ≤ startX s p.node.pt := by
    apply reach.induction
    · exact ⟨h.launch_gate near, h.launch_lit lo near⟩
    · intro _ _ _ step _
      obtain ⟨_, r, _⟩ := step.move
      exact h.advance step.can.2.2 r step.sep
  refine ⟨h.safe g, fun y d => ?_, fun y d z => ⟨g.1, a, ?_⟩⟩
  · vprice [a, h.start_factor s y p.node.pt, h.shift d]
  · vprice [h.post_factor s y p.node.pt, h.shift d, z.2.2, h.small, h.zone_post, h.positive]

end Course
end

variable {c : Clock} {C B E : ℝ}

theorem course [Streets] (gc : c.Good s.region) {lit : Prop}
    (p : Ev (Pocket s x C c.δ lit)) :
    ∃ B E : ℝ, Ev (Course s x lit c C B E) := by
  obtain ⟨B, r⟩ := ride s (p.mono Pocket.toMap)
  obtain ⟨E, _, en⟩ := Streets.step s.region
  have factor_le : Ev (‖factor C‖ ≤ c.δ⁻¹) := by
    evt [p]
    price only [p.factor_one, p.factor, p.aperture, p.pos]
  have pos := c.eventual
  have fb : c.D.Bd 0 (factor C) := by
    dominance only [factor_le, gc.delta, gc.scope.margin.pos]
  have tiny : Ev (factor C * √c.d ≤ c.δ) := by
    dominance only [fb, gc.delta, c.mag, pos, gc.scope.margin.pos]
  have disp : Ev (E * c.d ≤ √c.d / 3) := by
    dominance only [c.mag, pos]
  have err : Ev (factor C * ((B+2)*fuzz) ≤ C⁻¹ * c.d/100) := by
    have cpos : 0 < C := Ev.const_iff.mp (p.mono fun p => zero_lt_one.trans_le p.one)
    dominance only [gc.dk.bd fb, fuzz.small, gc.d_mag, pos, cpos]
  refine ⟨B, E, ?_⟩
  evt [p, r, tiny, err, disp, en c gc] with p r tiny err disp en
  exact ⟨p, r, tiny, err, disp, en⟩

open Filter Topology in
theorem pad (hx : Base s x) (gc : c.Good s.region)
    (h : Ev (Course s x (Lit s x) c C B E)) : Pad s x c := by
  have m := gc.scope.margin
  have host : Ev (∀ y, dist y x ≤ 1.5*c.δ → s.region.actual y = s.region.host y) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun d => gc.scope.away ?_ ?_
    · evt [h, d]
      exact (h.safe (h.local_gate (d.trans (by price only [h.pos])))).mono
        (by price only [h.pos])
    · have tiny : Ev (shutter ^ (0.8 : ℝ) ≤ c.δ/2) := by
        dominance only [shutter_mag, toll_pos, show Ev (0 < shutter) from Ev.all shutter_pos,
          m.mag, m.pos]
      evt [h, d, tiny]
      intro l hl t ht
      vprice [d, tiny, h.clear l hl t ht]
  refine ⟨hx, gc, ?_, ?_, ?_, ?_⟩
  · evt [h, host]
    intro y d
    have de : dist y x < 1.5*c.δ := by price only [d, h.step, h.pos]
    have e : s.region.actual =ᶠ[𝓝 y] s.region.host :=
      (Metric.isOpen_ball.eventually_mem (Metric.mem_ball.mpr de)).mono
        fun z hz => host z (Metric.mem_ball.mp hz).le
    refine ⟨h.launch_gate d, h.safe (h.launch_gate d), e.eq_of_nhds, ?_⟩
    change (s.region.frozen.eWave s.region.actual y, _) =
      (s.region.frozen.eWave s.region.host y, _)
    unfold Frozen.eWave
    rw [Frozen.input_congr_at (s := s.region.frozen) e rfl]
    rfl
  · intro y d l hl t ht
    have gap : Ev (c.δ ≤ dist y (l.pt t)) := by
      evt [h, d, hl, ht]
      exact h.launch_clear d l hl t ht
    vdom [gap, m.mag, m.pos]
  · intro lit y d
    have lo : Ev (3 + c.δ ≤ startX s y) := by
      evt [h, d]
      exact h.launch_lit lit d
    unfold Lit
    constructor <;> vdom [lo, m.mag, m.pos]
  · intro dim
    evt [h]
    exact fun _ => h.launch_dim dim

lemma length [Ladder] (gc : c.Good s.region) :
    Ev ((steps c : ℝ) ≤ c.D.val ^ 2) := by
  have le : Ev (2 * (coin 220 * Real.log K.val) * c.D.val + 1 ≤ c.D.val ^ 2) := by
    dominance only [gc.domLog]
  evt [le]
  unfold steps
  price only [le, c.D.one_lt]

theorem ticket [Ladder] (gc : c.Good s.region)
    (h : Ev (Course s x (Lit s x) c C B E)) (lit : Lit s x)
    (j : ℋ (Seam s)) (seam : GoodSeam s c x j) :
    Ticket s x c (board s c j) := by
  refine ⟨seam, ?_, ?_, length gc, Ev.all ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · evt [seam.freq] with f
    exact (Real.rpow_pos_of_pos K.pos _).trans_le f.1
  · evt [h, seam.near] with h n
    exact h.launch_clear n
  · evt [h, seam.near] with h n
    exact fun p hp => (h.trace lit n p hp).1
  · evt [h, seam.near] with h n
    exact fun p hp => (h.trace lit n p hp).2.1
  · evt [h, seam.near] with h n
    exact fun p hp => (h.trace lit n p hp).2.2

variable [Ladder]

/-! ### Duration and economic controls -/

variable {I : ℋ (Trip s)} {p : ℋ Point}

namespace Ticket
variable (t : Ticket s x c I)
include t

omit [Ladder] in
lemma window :
    Ev (coin 220 * Real.log K.val ≤ I.steps * (c.d/2) ∧
        I.steps * (3*c.d/2) ≤ 4*coin 220 * Real.log K.val) := by
  have k : 0 < coin 220 := mul_pos a_pos (Epoch.big_pos _)
  have e : Ev (2 / coin 220 ≤ Real.log K.val) :=
    (K.large (Real.exp _)).mono (fun h => (Real.le_log_iff_exp_le K.pos).mpr h)
  evt [e, t.stops] with e z
  rw [z.1]
  unfold steps Clock.d
  rw [mul_assoc 4]
  have z' := (div_le_iff₀' k).mp e
  generalize coin 220 * Real.log K.val = x at z' ⊢
  have xd : 2 ≤ x * c.D.val := z'.trans (le_mul_of_one_le_right (by price only [z']) c.D.one_lt.le)
  have d := c.D.pos
  have lo := Nat.le_ceil (2*x*c.D.val)
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 2*x*c.D.val by price only [xd])
  generalize ⌈2*x*c.D.val⌉₊ = n at lo hi ⊢
  constructor <;> field_simp <;> price only [lo, hi, xd]

lemma durationBd :
    K.Bd (coin 221) (Real.exp
      (max (Shape.red.rate s.region) 0 * (I.steps * (3*c.d/2)))) := by
  apply Scale.Bd.of_le
  evt [t.window] with w
  rw [K.pow_eq_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have le : Shape.red.rate s.region ≤ 1 := by cases s <;> norm_num [Side.region, Shape.rate]
  exact (mul_le_of_le_one_left (by have := c.pos; positivity)
    (max_le le zero_le_one)).trans (w.2.trans (mul_le_mul_of_nonneg_right
      (by price only) (Real.log_nonneg K.one_lt.le)))

omit [Ladder] in
lemma age (hp : Ev (I.Reaches c.d (stepReach c s.region) p)) :
    ∃ T : ℝ, K.Mag T (Real.exp (p.node.t - I.start.s)) ∧ T ≤ 4*coin 220 := by
  have lo : K.Lo 0 (Real.exp (p.node.t - I.start.s)) := by
    apply Scale.Lo.of_ge
    evt [hp]
    rw [Real.rpow_zero, Real.norm_of_nonneg (Real.exp_pos _).le, Real.one_le_exp_iff]
    price only [hp.elapsed.1, c.pos]
  have hi : K.Bd (4*coin 220) (Real.exp (p.node.t - I.start.s)) := by
    apply Scale.Bd.of_le
    evt [hp, t.window] with hp w
    rw [K.pow_eq_exp, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    price only [hp.elapsed.2, hp.count.1, c.pos, w.2]
  obtain ⟨T, m⟩ := hi.modt.mag lo.not_negl
  exact ⟨T, m, m.lo.le hi⟩

lemma fare_cost (guard : Transit.Protected c I)
    (hp : Ev (I.Reaches c.d (stepReach c s.region) p)) :
    K.Lo (s.region.base/2) p.node.freq ∧ K.Bd cap p.node.freq := by
  obtain ⟨T, dur, limit⟩ := t.age hp
  obtain ⟨m, f⟩ := guard.fare p T hp dur
  have range : 0 ≤ m ∧ m ≤ a := by
    cases s
    · rw [(f.annulus rfl).2]
      price only
    · have z := f.exterior rfl
      exact ⟨z.1, z.2.trans ((mul_le_mul_of_nonneg_left limit
        (by price only)).trans (by price only))⟩
  obtain ⟨lo, hi⟩ : K.Lo s.region.base I.start.node.freq ∧
      K.Bd (coin 50) I.start.node.freq := t.seam.bounds
  constructor
  · dominance only [lo, f.scale, range.1, s.region.base_pos]
  · dominance only [lo, hi, f.scale, range.2]

omit [Ladder] in
/-- Exponential gain T in powers. In the annulus case T=0:
Transit implies no waiting at log scale there. -/
lemma limits (guard : Transit.Protected c I) (hp : Ev (I.Reaches c.d (stepReach c s.region) p)) :
    ∃ T : ℝ, 0 ≤ T ∧
    (Ev (I.steps ≤ p.n) → coin 220 ≤ T) ∧
    K.Mag (-T) (Real.exp (Shape.red.rate s.region * (p.node.t - I.start.s))) := by
  obtain ⟨T, dur, _⟩ := t.age hp
  obtain ⟨_, f⟩ := guard.fare p T hp dur
  refine ⟨T, f.nonneg, fun endp => ?_, ?_⟩
  · refine Scale.Lo.le (.of_ge ?_) dur.bd
    evt [hp, endp, t.window] with hp endp w
    rw [K.pow_eq_exp, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    price only [w.1, endp, c.pos, hp.elapsed.1]
  · have e : -T = Shape.red.rate s.region * T := by
      cases s
      · rw [(f.annulus rfl).1, mul_zero, neg_zero]
      · exact (neg_one_mul _).symm
    exact e.symm ▸ dur.exp_mul _

omit t [Ladder] in
lemma pay {T n j : ℝ} (exp : K.Mag (-T)
      (Real.exp (Shape.red.rate s.region * (p.node.t - I.start.s))))
    (l : Ev (n ≤ p.l)) (hi : -T + (Run.fee * (a + cap) - spillGain * n) ≤ j) :
    K.Bd j (cost s I p) :=
  (exp.bd.mul (spill_bd _ l)).mono hi

lemma budget (guard : Transit.Protected c I) (hp : Ev (I.Reaches c.d (stepReach c s.region) p)) :
    K.Bd (coin 61) (cost s I p) := by
  obtain ⟨_, nn, _, e⟩ := t.limits guard hp
  exact pay e (Ev.all (Nat.cast_nonneg _)) (by price only [nn])

lemma closed (guard : Transit.Protected c I) (hp : Ev (I.Reaches c.d (stepReach c s.region) p))
    (stop : Ev (¬ I.Can p)) (accept : Ev (I.accept p.node)) :
    K.Bd (-coin 219) (cost s I p) := by
  obtain ⟨_, nn, lim, e⟩ := t.limits guard hp
  by_cases long : Ev (I.steps ≤ p.n)
  · exact pay e (Ev.all (Nat.cast_nonneg _)) (by price only [lim long])
  · have spilled : Ev ((spill : ℝ) ≤ p.l) := by
      evt [Ev.not_iff.mpr long, stop, accept, t.stops] with lt stop a s
      rw [← s.2]
      exact Nat.cast_le.mpr (le_of_not_gt fun h => stop ⟨lt_of_not_ge lt, h, a⟩)
    exact pay e spilled (by unfold spill; price only [nn])

lemma trail (pad : Pad s x c) (guard : Transit.Protected c I) : Trail s c I := by
  refine ⟨⟨t.seam.start, ?_, t.length, t.safe, ?_, fun _ => t.fare_cost guard⟩, t.durationBd,
    fun _ => t.budget guard, ?_, ?_⟩
  · have less : Ev (c.d ^ 8 ≤ c.δ) := by
      dominance only [c.mag, pad.good.delta, pad.good.scope.margin.pos]
    evt [t.away, less] with a l
    exact fun _ h _ ht => l.trans (a _ h _ ht)
  · exact guard.gap.mono fun g p hp _ => g p hp
  · intro p y hp d
    have small : Ev (√c.d ≤ 1) := Ev.all (Real.sqrt_le_one.mpr c.lt_one.le)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · evt [t.start, hp, d] with st hp d
      exact st p hp y d
    · have b : Ev (|y 0 - x 0| ≤ 2 + 2*c.D.val^2) := by
        evt [t.length, t.seam.near, hp, d, small] with l n hp d small
        have i : |I.start.s - x 0| ≤ 1 :=
          (dist_le_pi_dist I.start.pt x 0).trans (n.trans small)
        have j : |y 0 - p.node.t| ≤ 1 :=
          (dist_le_pi_dist y p.node.pt 0).trans (d.trans small)
        price only [c.pos, c.lt_one, i, j, l, hp.elapsed, hp.count.1]
      have near : K.Bd 0 (y 0 - x 0) := by dominance only [b, pad.good.sub]
      vdom [near, pad.time, a_pos]
    · evt [t.safe, hp, d, small, pad.good.scope.margin.pos] with sf hp d small pos
      refine space_near ?_ (d.trans small)
      have m := (sf p hp).mem pos.le
      cases s <;> exact m.1
  · intro p y hp stop d z
    apply t.closed guard hp stop
    evt [t.exit, hp, d, z] with e hp d z
    exact e p hp y d z

end Ticket

variable [Air] [Streets]

theorem choose_ramp (s : Side) (x : ℋ (X 4)) (hx : Base s x) (h : Clear s x) :
    ∃ c, Ramp s x c := by
  obtain ⟨_, δ, m, p⟩ := pocket hx h
  obtain ⟨S, scope⟩ := Air.scope s.region δ m
  obtain ⟨η, m', r⟩ := Streets.ready _ _ _ scope spill
  obtain ⟨D, good, _⟩ := scope.clock η m' scope.sub
  obtain ⟨_, _, q⟩ := course good p
  have pad := pad hx good q
  refine ⟨_, pad, ?_⟩
  intro lit j hj
  have t := ticket good q lit j hj
  exact ⟨_, Ev.all rfl, t.trail pad (r D good _ _ t.ok t.away t.length (Ev.all le_rfl) t.safe)⟩

end

theorem ramp : Usually (∀ (s : Side) (x : ℋ (X 4)), Base s x → Clear s x →
    ∃ c, Ramp s x c) := by
  refine (Streets.usually.and (Air.usually.and ladder)).mono ?_
  rintro _ ⟨_, _, _⟩
  exact choose_ramp

end Route

/-!
## Fuel: paying for a launch seam

Take the route prepared for a clear issue point, and run the propagation
machine to pay the real part of each individual seam current.
-/

section Fuel

variable [Epoch]

omit [Epoch] in
theorem Charge.from_tame {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : (ℋ (X 4)) → Prop} {b c : ℝ} {f : ℋ (X 4 → F)} (hb : 0 ≤ b)
    (tame : ∀ x : ℋ (X 4), K.Tame x b c f)
    (hit : ∀ x : ℋ (X 4), Ev (f x ≠ 0) → P x) : Charge P b c f where
  smooth := Ev.forall_iff.mpr fun x => (tame x).smooth.mono fun g _ => g
  band := (View.band_zero_all hb).mpr (fun x => (tame x).sym)
  hit := hit

section

/-- Read the real part of the first twin field at a point. -/
def voice : (Twin.Idx IdS → ℂ) →L[ℝ] (IdS → ℝ) :=
  .pi fun i => Complex.reCLM.comp (.proj (false, i))

theorem voice_op [Cur] (s : Side) {w : Shape.red.Field} {x : X 4} (reg : CAt 2 w x) :
    op s (voice ∘ w) x = voice (((0 : Coupler .red).op s.region).act w x) :=
  Twin.single_re _ (reg.row false)

abbrev Ledger [Cur] (s : Side) := Book s.region .red

def issue [Cur] (s : Side) (B : Ledger s) (j : Seam s) (z : ℂ) : TenF :=
  fun y => voice ((2*z) • B.J 0 j y)

/-- Book for a ramp. Credits issued for all seam atoms meeting the
launch conditions (if away from inlet). -/
structure Credit (s : Side) (x : ℋ (X 4)) (c : Clock) (B : ℋ (Ledger s)) : Prop where
  works : Book.Works c 0 cap B
  timing (j : ℋ (Seam s)) : GoodSeam s c x j →
    Ev (∀ z (y : X 4), y 0 < j.s → issue s B j z y = 0)
  pays : Lit s x → ∀ j : ℋ (Seam s), GoodSeam s c x j →
    ∀ z : ℋ ℂ, K.Bd (coin 50) z → Claim s (coin 70) (issue s B j z)

end

variable [Ladder] {s : Side} {x : ℋ (X 4)} {c : Clock}
  {B : ℋ (Ledger s)}

theorem seam_time (book : Book.Works c 0 cap B)
    (pad : Pad s x c) (j : ℋ (Seam s)) (good : GoodSeam s c x j) :
    Ev (∀ z (y : X 4), y 0 < j.s → issue s B j z y = 0) := by
  have safe : Ev (s.region.safeAt c.δ j.pt) := by
    evt [pad.ready, good.near] with r n
    exact (r _ n).2.1
  obtain ⟨lo, hi⟩ := good.bounds
  obtain ⟨m, f⟩ := hi.modt.mag lo.not_negl
  have limits : m ∈ Set.Icc (s.region.base/2) cap := by
    constructor <;> price only [lo.le f.bd, f.lo.le hi, s.region.base_pos]
  evt [(book.at_atom pad.good safe f limits).short_J] with sup
  intro z y early
  have zero : B.J 0 j y = 0 := by
    by_contra nz
    exact early.not_ge (sup y nz).1.1
  rw [issue, zero, smul_zero, map_zero]

namespace Trail

variable {I : ℋ (Trip s)} {S : ℋ (Solution s.region .red)}
variable (t : Trail s c I) (sol : Solution.Good c (stepReach c s.region) cap 0 B I S)
include t sol

lemma body : Charge (LocalHit s) (coin 63) (coin 63) S.body := by
  unfold Solution.body
  refine (Charge.sum (b := coin 62) (c := coin 62) sol.card.1 ?_).raise
    (by price only) (by price only)
  intro i hi
  obtain ⟨lt, paid, fit⟩ := sol.piece_info hi
  have reach := paid.mono Term.Paid.reaches
  refine Charge.from_tame (by price only) ?_ ?_
  · intro x
    obtain ⟨m, l, g⟩ := t.valid.scale _ reach
    have w : K.Bd (coin 61) (S.piece i).weight :=
      .of_dom ((weight_dom paid).trans (t.budget _ reach).dom)
    refine ((Scale.Tame.const w).smul (sol.wave i lt m g x)).weaken ?_ ?_
    · price only [l.2]
    · price only
  · intro x hx
    apply t.position _ _ reach
    evt [fit, hx] with p nz
    exact (p.support x (fun e => nz (by rw [Pi.smul_apply, e, smul_zero]))).2

lemma kept {w : ℋ ℂ} (hw : K.Bd (coin 51) w) :
    Charge (LocalHit s) (coin 70) (coin 70) (fun x => voice (w • S.body x)) := by
  have h := t.body sol
  refine ⟨?_, ((h.band.const_smul hw).map voice).mono le_rfl
    (by price only) (by price only), ?_⟩
  · evt [h.smooth] with s
    exact fun x hx => voice.contDiff.contDiffAt.comp x ((s x hx).const_smul w)
  · intro x hx
    apply h.hit
    evt [hx]
    intro e
    exact hx (by rw [e, smul_zero, map_zero])

lemma terminal (gc : c.Good s.region) (book : Book.Works c 0 cap B) (hx : Ev (x ∈ zone s)) :
    K.Bd (-coin 215) (S.terminal 0 B x) := by
  have radius : Ev (K.val ^ (-0.9 * s.region.mesh) ≤ √c.d) := by
    dominance only [gc.d_mag, c.eventual, s.region.mesh_pos]
  unfold Solution.terminal
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine (sol.card.2.dhsum (b := -coin 216) ?_).mono (by price only)
  intro i hi
  obtain ⟨paid, stop⟩ := sol.stop_info hi
  have reach := paid.mono Term.Paid.reaches
  obtain ⟨m, l, f⟩ := t.valid.scale _ reach
  have atj := book.reached gc t.valid reach f
  by_cases short : Ev (dist x (S.stop i).atom.pt ≤ √c.d)
  · have w : K.Bd (-coin 219) (S.stop i).weight :=
      .of_dom ((weight_dom paid).trans (t.exit _ _ reach stop short hx).dom)
    exact (w.smul (atj.tame_J x).val).mono (by price only [l.2])
  · apply Scale.Bd.zero.congr
    evt [atj.short_J, radius, Ev.not_iff.mpr short] with sup r n
    have zero : B.J 0 (S.stop i).atom x = 0 := by
      by_contra nz
      exact n ((sup x nz).2.trans r)
    rw [zero, smul_zero]

variable [Air]

omit t sol in
lemma vacuum (hx : Ev (x ∈ zone s)) :
    Ev (s.region.Vac s.region.actual x (K.val ^ (-s.region.soft)) (-coin 222)) := by
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun d => ?_
  have mem : Ev (y ∈ vacZoneX s) := by
    evt [vac_ball s, hx, d] with h z r
    exact h x z r
  obtain ⟨lo, hi⟩ := Air.vacuum s
  apply Ev.and_iff.mpr
  have gap : coin 222 < a * vacX := by unfold vacX; price only
  constructor
  · dominance only [lo.bd.of_val y mem, gap]
  · dominance only [hi.bd.of_val y mem, gap]

lemma residual (hx : Ev (x ∈ zone s)) : K.Bd (-coin 215) (S.residual 0 B I x) := by
  have dom := sol.equation x _ ((vacuum hx).mono Or.inr)
  dominance only [dom, t.duration]

end Trail

variable [Air]

/-- Project the weighted Run solution (real part of first row)
to pay for a seam current. No slow debt. At zone points even
the terminal currents are tiny. -/
theorem trail_pay (book : Book.Works c 0 cap B)
    (gc : c.Good s.region)
    {I : ℋ (Trip s)} (t : Trail s c I)
    {S : ℋ (Solution s.region .red)}
    (sol : Solution.Good c (stepReach c s.region) cap 0 B I S)
    (z : ℋ ℂ) (hz : K.Bd (coin 50) z) :
    Claim s (coin 70) (issue s B I.start z) := by
  have w : K.Bd (coin 51) (2*z) := by dominance only [hz]
  refine Claim.by_solution _ (t.kept sol w) ?_
  intro x hx
  let bad : ℋ (Twin.Idx IdS → ℂ) :=
    (2*z) • (S.residual 0 B I x - S.terminal 0 B x)
  have size : K.Bd (coin 51 + -coin 215) bad :=
    w.smul ((t.residual sol hx).sub (t.terminal sol gc book hx))
  have proj : K.Bd (coin 70 - coin 210) (voice bad) :=
    (Scale.Bd.of_dom (size.dom.clm voice)).mono (by price only)
  apply proj.congr
  evt [(t.body sol).smooth] with reg
  have r : CAt 2 S.body x := (reg x trivial).lower le_top
  have sm : CAt 2 ((2*z) • S.body) x := r.const_smul (2*z)
  change voice bad = op s (voice ∘ ((2*z) • S.body)) x - issue s B I.start z x
  rw [voice_op _ sm, Twin.act_smul _ _ r, issue, ← map_sub]
  dsimp only [bad]
  rw [Solution.residual, Pi.add_apply, Pi.sub_apply, add_sub_cancel_right, smul_sub]

theorem Ramp.credit (p : Ramp s x c)
    (h : Runs c (stepReach c s.region) s.region (0 : ℋ (Coupler .red)) cap) :
    ∃ B : ℋ (Ledger s), Credit s x c B := by
  obtain ⟨B, b, r, solve⟩ := h
  refine ⟨B, b, seam_time b p.toPad, ?_⟩
  intro lit j seam z hz
  obtain ⟨I, e, t⟩ := p.trail lit j seam
  apply (trail_pay b p.good t (solve I t.valid) z hz).congr
  evt [e]
  rw [e]
  intro _ _
  rfl

end Fuel

/-!
## Ignition: launch on a ramp

Use of a launch:
* for a clear seam with inlet clearance, pay off the whole debt
  via propagation.
* without inlet clearance, only use the early part of the launch,
  which solves exactly and so comes under strict support control
  from the inlet function. Remaining debt is clear, as desired.

These two steps use different budgets (further debt can be paid).
-/

section Ignition

epoch_bundle Motors where
  launch := Launch.launch
  ramp := XBand.ramp
  runs := Run.run

section

def both : (IdS → ℝ) →L[ℝ] Twin.Idx IdS → ℂ :=
  .pi fun i => Complex.ofRealCLM.comp (.proj i.2)

def shunt (f : TenF) : Shape.red.Field := both ∘ f

variable [Epoch]

/-- A launch with clearance and subsequent credit as needed. -/
structure Spark (s : Side) (b : ℝ) (f : ℋ TenF) (x : ℋ (X 4))
    (c : Clock) (B : ℋ (Ledger s)) (L : ℋ (Launch.Output s.region .red)) : Prop where
  patch : Patch s b f x
  cost : b ∈ Set.Icc (coin 10) (coin 30)
  pad : Pad s x c
  credit : Credit s x c B
  launched : Launch.Launched c 0 0 b b b B x (shunt f) L

variable {s : Side} {f : ℋ TenF} {x : ℋ (X 4)}
  {c : Clock} {B : ℋ (Ledger s)} {L : ℋ (Launch.Output s.region .red)}

theorem ignite_source {b : ℝ} (p : Patch s b f x) (h : Pad s x c) :
    Launch.Source c s.region 0 0 b b x (shunt f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, p.bill.band.map both⟩
  · evt [h.ready] with r
    exact (r x (by rw [dist_self]; positivity)).2.1
  · exact h.ready.mono fun r y d => (r y d).2.2.2
  · exact fun _ _ => .zero
  · have le : Ev (H.val⁻¹ ≤ c.d ^ 3) := by
      dominance only [h.good.d_mag, c.eventual, a_pos]
    evt [p.small, le] with sm le
    intro y hy
    have nz : f y ≠ 0 := by
      intro e
      exact hy (by change both (f y) = 0; rw [e, map_zero])
    exact (sm y nz).trans le
  · evt []
    funext y i
    exact Complex.conj_ofReal _
  · evt [p.bill.smooth] with reg
    exact fun y hy => both.contDiff.contDiffAt.comp y (reg y hy)

theorem ignite [Motors] [Ladder] [Air] {b : ℝ} (p : Patch s b f x)
    (hb : b ∈ Set.Icc (coin 10) (coin 30)) (clear : Clear s x) :
    ∃ (c : Clock) (B : ℋ (Ledger s)) (L : ℋ (Launch.Output s.region .red)),
        Spark s b f x c B L := by
  obtain ⟨c, r⟩ := Motors.ramp s x p.toBase clear
  have lo := s.region.base_le
  obtain ⟨B, k⟩ := r.credit (Motors.runs _ .red _ _ _ r.good (Coupler.good_zero ..)
    (lo.trans (by price only)))
  have lim : 2 * s.region.base ≤ b := by price only [lo, hb.1]
  obtain ⟨_, h⟩ := Motors.launch s.region .red c r.good 0 B 0 b b b cap lim
    (hb.2.trans (by price only)) (by price only [hb.1]) le_rfl k.works
  exact ⟨_, _, _, p, hb, r.toPad, k, h x (shunt f) (ignite_source p r.toPad)⟩

abbrev Burn [Cur] (s : Side) := Launch.Output s.region .red

/-- Launch solution payment. -/
def light [Cur] {s : Side} (L : Burn s) : TenF := voice ∘ L.u

/-- Launch slow debt. -/
def smoke [Cur] {s : Side} (L : Burn s) : TenF := fun x => -voice (L.low x)

/-- Remaining seam currents of the launch. See `Spark.equation`. -/
def due [Cur] {s : Side} (B : Ledger s) (L : Burn s) : TenF :=
  fun x => ∑ j ∈ L.atoms, issue s B j (L.coeff j) x

namespace Spark
variable {b : ℝ} (h : Spark s b f x c B L)
include h

lemma smooth : Ev (COn ⊤ (light L) Set.univ) := by
  evt [h.launched.smooth] with reg
  exact fun x hx => voice.contDiff.contDiffAt.comp x (reg.1 x hx)

lemma band : plain.Band 0 b (b + Launch.fee s.region 0 b) (light L) :=
  h.launched.band.map voice

lemma support : Ev (∀ y, light L y ≠ 0 → dist y x ≤ √c.d) := by
  evt [h.launched.support] with sp
  intro y hy
  exact (sp y (fun e => hy (by change voice (L.u y) = 0; rw [e, map_zero]))).1

lemma delayed : Ev (∀ y, smoke L y ≠ 0 → dist y x ≤ √c.d ∧ x 0 + c.d ≤ y 0) := by
  evt [h.launched.delay] with dl
  intro y hy
  obtain ⟨d, t, _⟩ := dl y (fun e => hy (by rw [smoke, e, map_zero, neg_zero]))
  exact ⟨d, t⟩

omit h [Epoch] in
lemma voice_star (w : Twin.Idx IdS → ℂ) (z : ℂ) :
    voice (z • w + star (z • w)) = voice ((2*z) • w) := by
  rw [map_add, two_mul, add_smul, map_add]
  rfl

lemma equation :
    Ev (∀ y, op s (light L) y + smoke L y + due B L y = f y) := by
  evt [h.launched.smooth, h.launched.equation] with reg e
  intro y
  have a := congrArg voice (congrFun e y)
  rw [Pi.add_apply, map_add, Pi.add_apply, map_add, ← voice_op _ ((reg.1 y trivial).lower le_top),
    Finset.sum_apply, map_sum] at a
  simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, voice_star] at a
  change op s (light L) y + due B L y = f y + voice (L.low y) at a
  rw [add_right_comm, a, smoke, add_neg_cancel_right]

local instance [Cur] (s : Side) : Nonempty (Seam s) :=
  ⟨⟨0, default, .inl (false, default)⟩⟩

lemma seam [Ladder] (j : ℋ (Seam s)) (m : Ev (j ∈ L.atoms)) : GoodSeam s c x j := by
  have le : b+b ≤ coin 50 := by price only [h.cost.2]
  constructor
  · evt [h.launched.atoms, m] with g m
    exact (g j m).1
  · evt [h.launched.atoms, m] with g m
    obtain ⟨_, _, _, lo, hi⟩ := g j m
    exact ⟨lo, hi.trans (Real.rpow_le_rpow_of_exponent_le K.one_lt.le le)⟩
  · evt [h.launched.atoms, m] with g m
    exact (g j m).2.2.1

lemma early [Ladder] : Ev (∀ y : X 4, y 0 < x 0 + c.d → op s (light L) y = f y) := by
  have zero : Ev (∀ j ∈ L.atoms, ∀ y : X 4, y 0 < x 0 + c.d →
      issue s B j (L.coeff j) y = 0) := by
    refine Ev.forall_dep.mpr fun j => Ev.imp_iff.mpr fun m => ?_
    evt [h.credit.timing j (h.seam j m), h.launched.atoms, m] with t a m
    intro y hy
    exact t _ y (by rwa [(a j m).2.1])
  evt [zero, h.delayed, h.equation] with z d e
  intro y hy
  have sd : smoke L y = 0 := by
    by_contra nz
    exact hy.not_ge (d y nz).2
  have dd : due B L y = 0 := Finset.sum_eq_zero fun j m => z j m y hy
  rw [← e, sd, dd, add_zero, add_zero]

lemma neighborhood (y : ℋ (X 4)) (sp : Ev (dist y x ≤ √c.d))
    (start : Ev (3 ≤ startX s y)) : LocalHit s y := by
  have le : Ev (√c.d ≤ 1) := Ev.all (Real.sqrt_le_one.mpr c.lt_one.le)
  refine ⟨⟨start, ?_⟩, ?_⟩
  · have d : Ev (dist (y 0) (x 0) ≤ 1) := by
      evt [sp, le]
      exact (dist_le_pi_dist ..).trans (sp.trans le)
    vdom [d, h.patch.time, a_pos]
  · evt [sp, h.patch.zone, le] with sp z le
    exact space_near z.1 (sp.trans le)

lemma bright (lit : Lit s x) (y : ℋ (X 4)) (sp : Ev (dist y x ≤ √c.d)) :
    SlowHit s y := by
  obtain ⟨start, l⟩ := h.pad.lit lit y sp
  refine ⟨h.neighborhood y sp start, l, ?_⟩
  evt [h.pad.ready, sp] with r sp
  exact (r y sp).2.2.1

/-- Full use of the launch in the bright case (margin over start level 3). -/
lemma full [Ladder] (lit : Lit s x) : Claim s (coin 80) f := by
  have high := h.cost.2
  have fee : b + Launch.fee s.region 0 b ≤ coin 50 := by
    simp only [Launch.fee, Nat.cast_zero, zero_mul, add_zero]
    price only [high]
  have launch : Claim s (coin 80) (op s (light L) + smoke L) := by
    have limit : b + Launch.fee s.region 0 b ≤ coin 80 := by price only [fee]
    have slow : Launch.slow s.region ≤ dull := by
      cases s <;> dsimp [Launch.slow, Side.region, Region.base] <;> price only
    refine ⟨light L, smoke L,
      ⟨h.smooth, h.band.mono le_rfl (by price only [high]) limit, ?_⟩,
      ⟨?_, (h.launched.low.map voice).neg.mono le_rfl slow limit, ?_⟩, ?_⟩
    · intro y hy
      apply (h.bright lit y _).toLocalHit
      evt [h.support, hy] with s hy
      exact s y hy
    · evt [h.launched.smooth] with sm
      exact fun y hy => (voice.contDiff.contDiffAt.comp y (sm.2 y hy)).neg
    · intro y hy
      apply h.bright lit
      evt [h.delayed, hy] with d hy
      exact (d y hy).1
    · intro y _
      simp only [Pi.add_apply, sub_self]
      exact .zero
  have debt : Claim s (coin 80) (∑ j ∈ L.atoms, issue s B j (L.coeff j)) := by
    refine (Claim.sum (c := coin 70) (by price only [h.cost.1]) h.launched.card ?_).grow
      (by price only [high])
    intro j m
    apply h.credit.pays lit j (h.seam j m)
    have z := (h.launched.size j m).mono fee
    simp only [pow_zero, one_mul] at z
    dominance only [z]
  apply (launch.add debt).congr
  evt [h.equation] with e
  intro y _
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply]
  exact e y

end Spark

open Wave Wave.Energy Filter Topology Set

omit [Epoch] in
/-- Minimum principle in the early support. If the clock were too low
there, take its minimum on a compact prefix of the support. Locally
the wave equation is homogeneous so the support must descend. -/
theorem minimum {u : TenF} {P : LinearEq IdS} {T : ℝ}
    (reg : COn ⊤ u univ) (compact : IsCompact (tsupport u))
    (sm : COn ⊤ P univ) (good : ∀ y, (P.prin y).Good)
    (r : X 4 → ℝ) (temporal : ∀ y ∈ tsupport u, ClockAt (P.prin y).metric r y)
    (high : ∀ y : X 4, y 0 < T → Twin.single P u y ≠ 0 → 3 ≤ r y)
    (y : X 4) (hy : y 0 < T) (mem : y ∈ tsupport u) : 3 ≤ r y := by
  let pre := tsupport u ∩ {z | z 0 ≤ y 0}
  have cp : IsCompact pre :=
    compact.inter_right (isClosed_le (continuous_apply _) continuous_const)
  have base : y ∈ pre := ⟨mem, show y 0 ≤ y 0 from le_rfl⟩
  obtain ⟨z, ⟨hz, zt⟩, min⟩ := cp.exists_isMinOn ⟨y, base⟩
    (fun w hw => (temporal w hw.1).1.continuousAt.continuousWithinAt)
  refine le_trans ?_ (min base)
  by_contra! low
  have clk := temporal z hz
  have t : z 0 < T := lt_of_le_of_lt zt hy
  have desc : Descends (P.prin z).metric (tsupport u) z := by
    apply EX.descends (L := P) hz
    filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds t),
      clk.1.continuousAt.eventually (gt_mem_nhds low)] with w tw rw
    refine ⟨⟨(sm w trivial).lower le_top, good w⟩, (reg w trivial).lower le_top, ?_⟩
    by_contra nz
    exact lt_irrefl (r w) (lt_of_lt_of_le rw (high w tw nz))
  have h := desc {r} (by simpa only [Finset.mem_singleton, forall_eq] using clk)
  exact h (mem_of_superset self_mem_nhdsWithin fun w hw q =>
    (min (show w ∈ pre from ⟨hw, q.1.le.trans zt⟩)).not_gt (q.2 r (Finset.mem_singleton_self _)))

section
variable [Cur]

/-- Inlet clock with small time tilt. -/
theorem Map.clocks {C k : ℝ} (m : Map C) (low : k < C⁻¹) (t : ℝ)
    {y : X 4} (ok : y ∈ gate s) (pre : startX s y ∈ Icc 2 4) :
    ClockAt ((coeff s).prin y).metric (tilted (startX s) (-k) t) y := by
  have reg := m.start_reg s y trivial
  have tm := m.temporal s y
  refine ⟨(tilted_reg reg).lower le_top, tm.wpOf_isTime.mpr (tm.isTime_iff.mpr ?_)⟩
  intro v fut nz
  obtain ⟨r, w, pos, unit, future, e⟩ := via_unit tm fut nz
  rw [Chop.differential, e, map_smul, tilted_speed reg unit, ← sub_eq_add_neg]
  exact mul_pos pos (sub_pos.mpr (low.trans_le ((m.speed_sky ok unit future).start
    ⟨(by norm_num : (0.15:ℝ) ≤ 2).trans pre.1, pre.2.trans (by norm_num)⟩)))

/-- Ending a field before the launch seam. -/
def ending (s : Side) (t : ℝ) (u : TenF) (y : X 4) :=
  (1 - s.region.cut t y) • u y

structure Ends (s : Side) (v f : TenF) (x : X 4) (d C : ℝ) : Prop where
  trace (y : X 4) : y ∈ tsupport v → dist y x ≤ √d ∧ 3 ≤ startX s y
  defect (y : X 4) : op s v y ≠ f y →
    dist y x ≤ √d ∧ 3 + C⁻¹ * d/8 ≤ startX s y

namespace Map

/-- Cutting off while the launch solves: strict support with start ≥ 3,
and margin on the defect, by two temporal clocks. -/
theorem ends {C d : ℝ} (m : Map C) (u f : TenF) (x : X 4) (pos : 0 < d)
    (size : s.region.h ≤ d/4)
    (ready : ∀ y : X 4, dist y x ≤ √d → y ∈ gate s ∧ startX s y ∈ Icc 2 4)
    (coeffs : COn ⊤ (coeff s) univ)
    (smooth : COn ⊤ u univ)
    (support : ∀ y, u y ≠ 0 → dist y x ≤ √d)
    (early : ∀ y : X 4, y 0 < x 0 + d → op s u y = f y)
    (patch : ∀ y, f y ≠ 0 → y 0 ≤ x 0 + d/4 ∧ 3 ≤ startX s y) :
    Ends s (ending s (x 0 + d/2) u) f x d C := by
  have near : tsupport u ⊆ Metric.closedBall x √d :=
    closure_minimal (fun y hy => support y hy) Metric.isClosed_closedBall
  let t := x 0 + d/2
  let v := ending s t u
  have sub : tsupport v ⊆ tsupport u := by
    refine closure_mono ?_
    intro y hn e
    exact hn (by unfold v ending; rw [e, smul_zero])
  have bound (y) (hy : y ∈ tsupport v) : y 0 < x 0 + d := by
    by_contra! late
    have z := s.region.cut_right (show t + s.region.h < y 0 by
      unfold t; price only [size, pos, late])
    refine notMem_tsupport_iff_eventuallyEq.mpr (z.mono ?_) hy
    intro y e
    unfold v ending
    rw [e, Pi.one_apply, sub_self, zero_smul, Pi.zero_apply]

  have min (k : ℝ) (kn : 0 ≤ k) (low : k < C⁻¹) (y) (hy : y ∈ tsupport v) :
      3 ≤ startX s y + -k * (y 0 - (x 0 + d/4)) := by
    refine minimum smooth ((isCompact_closedBall x √d).of_isClosed_subset
      (isClosed_tsupport _) near) coeffs (fun y => (m.temporal s y).wpOf_good)
      (tilted (startX s) (-k) (x 0 + d/4)) ?_ ?_ y (bound y hy) (sub hy)
    · intro y hy
      exact m.clocks low _ (ready y (near hy)).1 (ready y (near hy)).2
    · intro y ht nz
      obtain ⟨le, ge⟩ := patch y (by rw [← early y ht]; exact nz)
      exact ge.trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr kn) (sub_nonpos.mpr le)))
  have cp := inv_pos.mpr (zero_lt_one.trans_le m.one)
  constructor
  · exact fun y hy => ⟨near (sub hy), by simpa using min 0 le_rfl cp y hy⟩
  · intro y err
    have late : x 0 + d/2 ≤ y 0 := by
      by_contra! lt
      apply err
      rw [← early y (by price only [pos, lt])]
      apply Twin.single_congr
      refine (s.region.cut_left lt).mono ?_
      intro y e
      rw [ending, e, Pi.zero_apply, sub_zero, one_smul]
    have zero : f y = 0 := by
      by_contra nz
      price only [(patch y nz).1, pos, late]
    have mem : y ∈ tsupport v :=
      Twin.tsupport_single (coeff s) v (subset_tsupport _ (err.trans_eq zero))
    refine ⟨near (sub mem), ?_⟩
    have mhalf := min _ (half_pos cp).le (half_lt_self cp) y mem
    price only [mhalf, mul_le_mul_of_nonneg_left late cp.le]

end Map
end

variable [Ladder] [Air]

def lamp [Cur] (x : X 4) (c : Clock) (L : Burn s) :=
  ending s (x 0 + c.d/2) (light L)

namespace Spark
variable (h : Spark s (coin 10) f x c B L)
include h

theorem ends (dim : ¬Lit s x) : ∃ C : ℝ, 1 ≤ C ∧ Ev (Ends s (lamp x c L) f x c.d C) := by
  obtain ⟨C, one, m⟩ := map_exists
  have size : Ev (s.region.h ≤ c.d/4) := by
    unfold Region.h
    dominance only [h.pad.good.d_mag, c.eventual, s.region.mesh_pos]
  have gap : Ev (H.val⁻¹ ≤ c.d/4) := by
    dominance only [h.pad.good.d_mag, c.eventual, a_pos]
  refine ⟨C, one, ?_⟩
  evt [m, size, gap, h.pad.ready, h.pad.dim dim, pde_global s, h.smooth, h.support, h.early,
    h.patch.small, h.patch.bill.starts] with m size gap ready dim p sm sp e small start
  refine m.ends _ _ _ c.pos size
    (fun y d => ⟨(ready y d).1, dim y d⟩) p.1 sm sp e ?_
  intro y nz
  have d : dist (y 0) (x 0) ≤ c.d / 4 :=
    (dist_le_pi_dist ..).trans ((small y nz).trans gap)
  exact ⟨by vprice [d], le_of_not_gt (fun l => nz (start y l))⟩

omit [Air] in
lemma tame (y : ℋ (X 4)) : K.Tame y (coin 10) (coin 11) (lamp x c L) := by
  have cut := s.region.tame_cut (x 0 + c.d/2) y
  have mesh : s.region.mesh ≤ coin 10 := by
    unfold Region.mesh
    price only [s.region.base_le]
  have l : K.Tame y (coin 10) (coin 10 + Launch.fee s.region 0 (coin 10)) (light L) :=
    ⟨h.smooth.mono fun g => g _ trivial,
      (View.band_zero_all (by price only)).mp h.band y⟩
  refine (((Scale.Tame.fixed 1).sub (cut.cap mesh)).smul l).mono ?_
  simp only [Launch.fee, Nat.cast_zero, zero_mul, add_zero]
  price only

lemma op_tame {C : ℝ} (e : Ev (Ends s (lamp x c L) f x c.d C)) (y : ℋ (X 4)) :
    K.Tame y (coin 30) (coin 30) (op s (lamp x c L)) := by
  by_cases hy : Ev (y ∈ tsupport (lamp x c L))
  · have ymem : Ev (y ∈ gate s) := by
      evt [hy, e, h.pad.ready] with hy e r
      exact (r y (e.trace y hy).1).1
    have q : K.Tame y (coin 0) (coin 0) (coeff s) :=
      ⟨(pde_global s).mono fun g => g.1 _ trivial,
        (View.band_zero_of (by price only)).mp (gate_coeff s) y ymem⟩
    exact ((h.tame y).single (q.cap (by price only))).weaken (by price only) (by price only)
  · apply Scale.Tame.of_zero
    evt [Ev.not_iff.mpr hy] with n
    exact notMem_tsupport_iff_eventuallyEq.mp fun m => n (Twin.tsupport_single _ _ m)

theorem short (hl : ¬ Lit s x) :
    Roll s (coin 30) f (fun y => Clear s y ∧ Lit s y) := by
  obtain ⟨C, one, e⟩ := h.ends hl
  have kept {g : ℋ TenF} (sp : Ev (tsupport g ⊆ tsupport (lamp x c L)))
      (tame : ∀ y : ℋ (X 4), K.Tame y (coin 30) (coin 30) g) :
      Charge (LocalHit s) (coin 30) (coin 30) g := by
    refine Charge.from_tame (by price only) tame ?_
    intro y hy
    have site := ((sp.and e).and hy).mono fun w => w.1.2.trace y (w.1.1 (subset_tsupport _ w.2))
    exact h.neighborhood y (site.mono And.left) (site.mono And.right)
  refine ⟨lamp x c L, kept (Ev.all (fun m => m)) (fun y =>
    (h.tame y).weaken (by price only) (by price only)),
    (kept (Ev.all (fun m => Twin.tsupport_single (coeff s) _ m)) (h.op_tame e)).basic, ?_⟩
  intro y _ err
  have defct := (e.and err).mono fun w => w.1.defect y w.2
  refine ⟨h.pad.clear y (defct.mono And.left), ?_⟩
  unfold Lit
  vdom [defct.mono And.right, h.pad.good.d_mag, c.eventual, one]

end Spark

end

/-- Clear patch steps of EXBand. -/
public theorem ignition : Usually (∀ s, InletStep s ∧ ClearStep s) := by
  refine (Motors.usually.and (Air.usually.and ladder)).mono ?_
  rintro _ ⟨_, _, _⟩ s
  have e : coin 10 ≤ coin 30 := by price only
  constructor
  · intro f x p clear
    obtain ⟨_, _, _, h⟩ := ignite p ⟨le_rfl, e⟩ clear
    exact h.short
  · intro f x p clear
    obtain ⟨_, _, _, h⟩ := ignite p ⟨e, le_rfl⟩ clear
    exact h.full

end Ignition

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand
