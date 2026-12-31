module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Seeds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsChargePoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price

/-!
# Lift of the launch metrics

Representatives at launch (in the connection variables). We work
directly with the Launch contracts; no change of gauge. This file
prepares their sizes on the launch slice and the accuracy of the
free approximation for the knob directions outside the core.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

set_option linter.unusedSectionVars false
set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real

open Geo
open Years hiding amp
open Launch Align Ultra
open scoped FastInstances.Euclidean Launch.Price

abbrev lens := Skin.polar

abbrev page (g) := lens.rep g

variable {g : Rep} {x y : V 4} {p : ESU}

lemma sp_dot (hx : rad (sp x) = π/2) {v} (hv : fderiv ℝ lens.z x v = 0) :
    sp x ⬝ᵥ sp v = 0 := by
  have h : sp x ≠ 0 := by intro e; rw [e, rad_zero] at hx; linarith [Real.pi_pos]
  have d := ((differentiableAt_rad h).hasFDerivAt.comp x
    (show HasFDerivAt sp (spCLM _) x from (spCLM _).hasFDerivAt)).cos
  rw [show lens.z = fun y => Real.cos ((rad ∘ sp) y) from funext Skin.polar_z, d.fderiv] at hv
  simpa [fderiv_rad h, hx, dir, smul_dotProduct, Real.pi_ne_zero, spCLM_apply] using hv

lemma matches_bg [Canvas.EmptyAPI] (n : Normalized g x) (hx : x ∈ lens.dom) (hz : lens.z x = 0) :
    lens.matchWall x (g x) (lens.bg x) := by
  intro v w hv hw
  have a := (Skin.polar_wall hx).mp hz
  exact (n a _ _ (sp_dot a hv) (sp_dot a hw)).trans
    ((Canvas.EmptyAPI.fg x).normalized (by rw [one_mul, a]) _ _ (sp_dot a hv) (sp_dot a hw)).symm

lemma print [Theory] (h : lens.Fits g 0 x) (hz : 0 ≤ lens.z x) :
    Print lens g (page g) x where
  cd := h.smooth
  metric := by
    have c := lens.chartAt h.mem
    have e : pull (eta 4) (page g (lens.showP x)).solder = _ := h.output.metric hz
    rw [visor, pull_mul, e, Skin.framed, c.back, ← pull_mul, c.jac_eq_inv,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr c.coord_det), pull_one]
  weyl _ := by
    rw [gain, visor, page, h.output.weyl hz]
    simp [Skin.correction, Cartan.metricTrace, show kulkarni (g x) 0 = 0 by ext; simp [kulkarni]]

variable [Request] [Design]

section
variable [Moment]

def sectionTimes := Metric.ball r0 (100 * r2)

lemma section_base : r0 ∈ sectionTimes := Metric.mem_ball_self (mul_pos (by norm_num) r2_pos)

lemma deck_of (hx : x ∈ lens.dom) (hz : 0 ≤ lens.z x) (ht : x 0 ∈ sectionTimes) :
    x ∈ deck :=
  ⟨le_of_lt ht, (Skin.polar_half hx).mp hz⟩

structure Ready (g : Rep) : Prop where
  valid : ∀ x ∈ deck, Canvas.Valid 1 ∞ g x
  wall : ∀ x ∈ deck, Normalized g x
  near : ∀ x ∈ deck, lens.Near x (g x)

namespace Ready
variable (h : Ready g)
include h

lemma fits (hx : x ∈ lens.dom) (hz : 0 ≤ lens.z x) (ht : x 0 ∈ sectionTimes) :
    lens.Fits g 0 x where
  mem := hx
  smooth := (h.valid _ (deck_of hx hz ht)).near_cd.self_of_nhds
  resid := contDiffAt_const
  near := h.near _ (deck_of hx hz ht)
  symm := (h.valid _ (deck_of hx hz ht)).near_sliced.mono fun _ a _ => a.isSymm
  euler := by
    filter_upwards [lens.nhds_dom hx, (continuous_apply 0).continuousAt.eventually
      (Metric.isOpen_ball.eventually_mem ht)] with y hy ht
    intro hw
    have a := (Skin.polar_half hy).mp hw.le
    have b : 1 * rad (sp y) < π / 2 := by
      rw [one_mul]
      exact lt_of_le_of_ne a (fun e => hw.ne' ((Skin.polar_wall hy).mpr e))
    have e := (h.valid y (deck_of hy hw.le ht)).ricci b
    rw [Skin.Euler, show lens.physical g = Canvas.phys 1 g from rfl, e]
    simp

variable [Theory] [Canvas.EmptyAPI]

lemma point (hp : p ∈ iSlab sectionTimes) :
    CmAt ESU ∞ (page g) p ∧ (page g p).Good p ∧ (page g p).c = 0 ∧
    residual (page g) p = 0 ∧ (page g p).solder.det ≠ 0 ∧
    (ESU.z p = 0 → pull₁ (tangent p) (page g p).a = 0) := by
  obtain ⟨x, hx, hz, ht, rfl⟩ :
      ∃ x ∈ lens.dom, 0 ≤ lens.z x ∧ x 0 ∈ sectionTimes ∧ lens.showP x = p := by
    have c := lens.chart_half hp.2
    exact ⟨_, c.mem, lens.positive_half hp.2, c.time.symm ▸ hp.1, c.showP⟩
  have f := h.fits hx hz ht
  refine ⟨f.cmAt_rep, f.output.good, f.output.c_zero, f.seat.residual_zero hz rfl, f.output.det,
    fun hw => ?_⟩
  have a := f.seat.wall (lens.fits_bg hx).seat ((lens.chartAt hx).z.trans hw) (by
    filter_upwards [lens.nhds_dom hx, (continuous_apply 0).continuousAt.eventually
      (Metric.isOpen_ball.eventually_mem ht)] with y hy ht
    exact fun z => matches_bg (h.wall _ (deck_of hy z.ge ht)) hy z)
  have b := a.1
  rw [lens.rep_bg hx, sub_zero] at b
  exact b.vanishes

lemma inscribed : Inscribed lens g sectionTimes (page g) where
  op := Metric.isOpen_ball
  reg _ hp := (h.point hp).1
  good _ hp := (h.point hp).2.1
  plain _ hp := (h.point hp).2.2.1
  res _ hp := (h.point hp).2.2.2.1
  wall _ hp := (h.point hp).2.2.2.2.2
  read _ hx hz ht := print (h.fits hx hz ht) hz

lemma actual : Actual sectionTimes (page g) := h.inscribed.toActual

lemma charge_eq [Geo.Atlas] [KV.TractorAPI] [EdgeAPI] [GeoExterior] [PairingAPI] (x) :
    (atLaunch g).pair x = 2/3 * beta r0 x (page g) (page g) := by
  change (charges (ink lens g) r0).pair x = _
  refine h.inscribed.charge_beta section_base (fun p hp => (h.point ?_).2.2.2.2.1) x
  exact ⟨show p.1 ∈ sectionTimes from (show p.1 = _ from hp.1).symm ▸ section_base, hp.2⟩

end Ready

/-! ## The launch slice in coordinates -/

structure Spot (x : V 4) : Prop where
  dom : x ∈ lens.dom
  half : 0 ≤ lens.z x
  time : x 0 = r0

lemma Spot.checks (hx : Spot x) (hy : y ∈ lens.checks x) : Spot y :=
  let h := Skin.checks_half hx.dom hx.half hy
  ⟨h.1, h.2.2, h.2.1.trans hx.time⟩

lemma Spot.rise (hx : Spot x) (hy : y ∈ lens.checks x) :
    rad (sp x) ≤ rad (sp y) := by
  rw [← Real.strictAntiOn_cos.le_iff_ge
      ⟨rad_nonneg _, le_of_lt (hx.checks hy).dom⟩ ⟨rad_nonneg _, le_of_lt hx.dom⟩,
    ← Skin.polar_z, ← Skin.polar_z]
  rcases hy with rfl|hy
  · exact le_rfl
  exact hy.2.2.2.2.trans (max_le le_rfl hx.half)

lemma Spot.clock (h : Spot x) : x 0 ∈ sectionTimes := h.time.symm ▸ section_base
lemma Spot.deck (h : Spot x) : x ∈ deck := deck_of h.dom h.half h.clock
lemma Spot.stripe (h : Spot x) : x ∈ lens.stripe := Skin.physical_stripe h.dom h.half
lemma Spot.showP (h : Spot x) : lens.showP x ∈ slice r0 :=
  let c := lens.chartAt h.dom
  ⟨c.time.symm.trans h.time, show 0 ≤ ESU.z _ by rw [← c.z]; exact h.half⟩

lemma spot_of (hp : p ∈ slice r0) : Spot (lens.back p) ∧ lens.showP (lens.back p) = p :=
  let c := lens.chart_half hp.2
  ⟨⟨c.mem, lens.positive_half hp.2, c.time.trans hp.1⟩, c.showP⟩

end

/-! ## Estimates on deck -/

variable [Scene] [Sparse] [Dial] [Motives] [Arenas] [Fleet] [Decks] [Voyage]

variable [LightBase] [ArenaAPI] [DeckBase] [DeckPrice]
variable {q : Hy Control}

lemma deck_light : Ev (deck ⊆ lightRegion ∧ deck ⊆ short) := by
  filter_upwards [show Ev (100 * r2 ≤ r0) by price []] with i h
  have a (x) (hx : x ∈ deck) : |x 0| ≤ 2 * r0 := by
    have t := abs_le.mp hx.1
    rw [abs_le]
    constructor <;> linarith [r0_pos]
  constructor
  · intro x hx
    exact ⟨(a x hx).trans (by linarith [r0_pos]), hx.2⟩
  · intro x hx
    exact ⟨(a x hx).trans (by linarith [r0_pos]), hx.2⟩

variable {z : Hy (V 4)}

lemma fill_bound (hz : Ev (z ∈ deck)) :
    AllJetAt .base (M ^ (0.4 : ℝ)) (arena.fill - lens.bg) z :=
  (ArenaAPI.alignment .cap).fill_close (by
    filter_upwards [hz, deck_light] with _ h e
    exact e.2 h)

lemma light_bound (hq : Ev (q ∈ controlSet)) (hz : Ev (z ∈ deck)) :
    AllJetAt b1 (m/M) (light (amp q)) z := by
  refine ((LightBase.price _ ?_).mono_budget b0_le_b1).mono
    (.of_le (.of_forall (norm_nonneg _)) (hq.mono (fun h => amp_bound h)))
  filter_upwards [hz, deck_light] with _ h e
  exact e.1 h

lemma slack_bound (hq : Ev (q ∈ controlSet)) :
    slack q ≲[b1] m/M * M^(0.1 : ℝ) := by
  unfold slack
  price [hq.mono (fun h => amp_bound h)]

lemma con_val {A : Hy ℝ} {f : Hy Rep} (c : Launch.Con b1 A f z) : ‖f z‖ ≲[b1] A := by
  rcases ev_or.mp (.of_forall (le_total |u z| (r0/4))) with h|h
  · simpa using (c.front h).val
  · exact (c.away (h.mono fun a => (le_trans (by linarith [r0_pos]) a))).val

lemma c0_bound (hq : Ev (q ∈ controlSet)) (hz : Ev (z ∈ deck)) :
    ‖launch q z - lens.bg z‖ ≲[b1] M ^ (0.4 : ℝ) := by
  have a := (con_val (DeckPrice.price (hq.and hz))).trans (slack_bound hq)
  have f := ((fill_bound hz).mono_budget b1.base_le).val
  have l := (light_bound hq hz).val
  have e : Ev (‖launch q z - lens.bg z‖ ≤
      ‖(launch q - arena.fill - light (amp q)) z‖ + ‖light (amp q) z‖ +
        ‖(arena.fill - lens.bg) z‖) :=
    .of_forall (by simp only [Pi.sub_apply]
                   exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
                     (add_le_add (norm_le_norm_sub_add _ _) le_rfl))
  price [e, a, f, l]

variable [Atlas] [Theory] [Quantitative] [Canvas.EmptyAPI]

lemma ready (hq : Ev (q ∈ controlSet)) : Ev (Ready (launch q)) := by
  obtain ⟨δ, hδ, h⟩ := lens.near_uniform
  have r : Ev (∀ x ∈ deck, ‖launch q x - lens.bg x‖ ≤ δ) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    price [hδ, c0_bound hq hz]
  filter_upwards [r, hq, DeckBase.valid, DeckBase.normalized] with i a b v n
  refine ⟨v _ b, n _ b, fun x hx => h ?_ (a _ hx)⟩
  have d : x ∈ lens.dom := hx.2.trans_lt (by linarith [Real.pi_pos])
  exact Skin.physical_stripe d ((Skin.polar_half d).mpr hx.2)

/-! Smooth estimates in either of two cases. -/

def Bright [UIdx] (q : Control) (x : V 4) : Prop :=
  q.1 ≤ 0.6 ∨ 100 * r0 ≤ rad (sp x)

structure Readable (q : Hy Control) (z : Hy (V 4)) : Prop where
  knob : Ev (q ∈ controlSet)
  spot : Ev (Spot z)
  bright : Ev (Bright q z)

namespace Readable

variable (a : Readable q z)
include a

lemma deck : Ev (z ∈ Launch.deck) := a.spot.mono fun h => h.deck

lemma checks {y : Hy (V 4)} (hy : Ev (y ∈ lens.checks z)) : Readable q y where
  knob := a.knob
  spot := (a.spot.and hy).mono fun h => h.1.checks h.2
  bright := by
    filter_upwards [a.bright, a.spot, hy] with i b s h
    exact b.imp_right fun e => e.trans (s.rise h)

lemma slack_jet : AllJetAt b1 (m / M * M ^ (0.1 : ℝ))
    (launch q - arena.fill - light (amp q)) z := by
  refine AllJetAt.mono ?_ (slack_bound a.knob)
  rcases ev_or.mp a.bright with l|l
  · exact DeckPrice.smooth (a.knob.and (a.deck.and l))
  · apply (DeckPrice.price (a.knob.and a.deck)).away
    filter_upwards [a.spot, l] with i s e
    rw [u, s.time]
    refine le_trans ?_ (neg_le_abs _); linarith [r0_pos]

lemma error : AllJetAt b1 (m/M) (launch q - arena.fill) z := by
  have l := light_bound a.knob a.deck
  exact (((a.slack_jet.mono (B := m/M) (by price [])).add l).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm)))

lemma near : AllJetAt b1 (M ^ (0.4 : ℝ)) (launch q - lens.bg) z :=
  ((a.error.mono (by price [])).add ((fill_bound a.deck).mono_budget b1.base_le)).congr
    (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma small {δ : ℝ} (hδ : 0 < δ) :
    Ev (lens.Small 0 δ (launch q) z) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have b := a.checks hy
  have k : Ev (jnorm (0+5) (launch q - lens.bg) y ≤ δ) := by
    price [hδ, (b.near (0+5)).bound]
  filter_upwards [k, ready a.knob, b.spot] with i h r s
  exact ⟨⟨_, r.fits s.dom s.half s.clock⟩, h⟩

lemma bound :
    ‖page (launch q) (lens.showP z)‖ ≲[b1] M^(0.4 : ℝ) := by
  obtain ⟨δ, C, d, c, h⟩ := lens.costs 0
  refine lens.checks_bound (x := z) (jnorm (0+5) (launch q - lens.bg)) c
    (fun _ hy => ((a.checks hy).near _).bound) ?_
  filter_upwards [a.spot, a.small d] with i s g
  intro B ey
  have t := h.rep s.stripe g ey
  rw [jnorm_zero] at t
  exact ⟨norm_nonneg _, t⟩

lemma compare {w : Hy Control} (b : Readable w z) :
    ‖page (launch q) (lens.showP z) - page (launch w) (lens.showP z)‖ ≲[b1] m/M := by
  obtain ⟨δ, C, d, c, h⟩ := lens.costs 0
  refine lens.checks_bound (x := z) (jnorm (0+5) (launch q - launch w)) c ?_ ?_
  · intro y hy
    have e : AllJetAt b1 (m/M) (launch q - launch w) y :=
      (((a.checks hy).error.sub (b.checks hy).error).congr
        (.of_forall (.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm)))
    exact (e _).bound
  filter_upwards [a.spot, a.small d, b.small d] with i s g k
  intro B ey
  have t := h.sub s.stripe g k ey
  rw [jnorm_zero] at t
  exact ⟨norm_nonneg _, t⟩

lemma dry_read : Readable (dry q) z :=
  ⟨a.knob.mono fun h => dry_mem h, a.spot, a.bright⟩

lemma residual_jet :
    AllJetAt b1 (m / M * M ^ (0.1 : ℝ)) (launch q - launch (dry q) - light (amp q)) z := by
  apply (a.slack_jet.sub a.dry_read.slack_jet).congr
  filter_upwards [LightBase.smul] with i l
  have e : light (amp (dry q)) = 0 := by rw [amp_dry, ← zero_smul ℝ (0:Axle), l, zero_smul]
  rw [e]
  exact .of_forall (fun _ => by dsimp; abel)

lemma residual_bound [WC.LightWall] [WC.LightEuler] :
    ‖page (launch q) (lens.showP z) - page (launch (dry q)) (lens.showP z) -
      linLight (amp q) (lens.showP z)‖ ≲[b1] m / M * M ^ (0.1 : ℝ) := by
  obtain ⟨δ, C, d, c, h⟩ := lens.costs 0
  refine lens.checks_bound (x := z) (fun y =>
    jnorm (0+5) (launch q - launch (dry q) - light (amp q)) y +
    jnorm (0+5) (light (amp q)) y *
      (jnorm (0+5) (launch q - lens.bg) y + jnorm (0+5) (launch (dry q) - lens.bg) y)) c ?_ ?_
  · intro y hy
    have b := a.checks hy
    price [(b.residual_jet (0+5)).bound, (light_bound b.knob b.deck (0+5)).bound,
      (b.near (0+5)).bound, (b.dry_read.near (0+5)).bound]

  filter_upwards [a.spot, a.small d, a.dry_read.small d, Auxiliary.realizes] with i s g k e
  intro B ey
  have t := h.remainder s.stripe g k (fun y hy => by
    have b := s.checks hy
    obtain ⟨r, h⟩ := e (amp q) y b.dom b.half
      (by rw [b.time, abs_of_pos r0_pos]; linarith [r0_pos])
    exact ⟨r, h.1.self_of_nhds⟩) ey
  rw [jnorm_zero] at t
  exact ⟨norm_nonneg _, t⟩

end Readable

/-! ## The erased wave and the knob response -/

section
variable [UIdx]

def base := launch 0

def pageAt (q) := page (launch q)

def dialSize := m / M

def erased := (√M)⁻¹ • page base

def response (q) := dialSize⁻¹ • (pageAt q - pageAt (dry q))

def weight (q : Control) : Axle := (q.2.1, q.2.2.2.1)

def Core (p : ESU) := rad (sp (lens.back p)) ≤ 100 * r0

lemma dial_pos : 0 < dialSize := div_pos m_pos M_pos

lemma weight_le {q} (hq : q ∈ controlSet) : ‖weight q‖ ≤ 1 := by
  have h := hq.2
  simp only [Metric.mem_closedBall, dist_zero_right, weight, Prod.norm_def, max_le_iff] at h ⊢
  exact ⟨h.1, h.2.2.1⟩

lemma zero_mem_control : (0:Control) ∈ controlSet := by
  exact ⟨⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self zero_le_one⟩

lemma light_mem {p} (hp : p ∈ slice r0) : p ∈ lightSlab :=
  ⟨hp.2, by rw [show p.1 = r0 from hp.1, abs_of_pos r0_pos]; linarith [r0_pos]⟩

end

abbrev On (p : Hy ESU) := Ev (p ∈ slice r0)

variable {u : Hy ESU}

lemma On.spot (hp : On u) : Ev (Spot (lens.back u)) := hp.mono fun a => (spot_of a).1

lemma On.showP (hp : On u) : Ev (lens.showP (lens.back u) = u) :=
  hp.mono fun a => (spot_of a).2

lemma On.base (hp : On u) : Readable 0 (lens.back u) :=
  ⟨.of_forall zero_mem_control, hp.spot, .of_forall (Or.inl (by show (0:ℝ) ≤ _; norm_num))⟩

lemma On.read (hp : On u) (hq : Ev (q ∈ controlSet)) (o : Ev (¬ Core u)) :
    Readable q (lens.back u) :=
  ⟨hq, hp.spot, o.mono fun a => Or.inr (le_of_not_ge a)⟩

lemma er_ready : Ev (Ready base) := ready (.of_forall zero_mem_control)

lemma On.cost (hp : On u) (f : Hy (ESU → ℝ)) {B : Hy ℝ}
    (h : f (lens.showP (lens.back u)) ≲[b1] B) : f u ≲[b1] B := by
  have e : Ev (f u = f (lens.showP (lens.back u))) := hp.showP.mono fun a => by rw [a]
  price [e, h]

lemma er_bound (hp : On u) : ‖page base u‖ ≲[b1] M ^ (0.4 : ℝ) :=
  hp.cost (fun p => ‖page base p‖) hp.base.bound

structure Entry (q : Hy Control) : Prop where
  knob : Ev (q ∈ controlSet)
  endpt : Ev (q.1 = 1)

namespace Entry
variable [DeckEnd] (a : Entry q)
include a

lemma dry_entry : Entry (dry q) := ⟨a.knob.mono fun h => dry_mem h, a.endpt⟩

lemma bound (hp : On u) (o : Ev (¬ Core u)) :
    ‖pageAt q u‖ ≲[b1] M ^ (0.4 : ℝ) :=
  hp.cost (fun p => ‖pageAt q p‖) (hp.read a.knob o).bound

lemma compare (hp : On u) (o : Ev (¬ Core u)) :
    ‖pageAt q u - page base u‖ ≲[b1] m/M :=
  hp.cost (fun p => ‖pageAt q p - page base p‖) ((hp.read a.knob o).compare hp.base)

lemma core (hp : On u) (c : Ev (Core u)) : Ev (pageAt q u = pageAt (dry q) u) := by
  filter_upwards [a.knob, a.endpt, hp.spot, hp.showP, c, DeckEnd.inner] with i k e s g ci h
  have t := lens.rep_congr s.dom (h _ k e _ s.deck ci)
  rw [g] at t
  exact t

lemma diff_bound (hp : On u) : ‖pageAt q u - pageAt (dry q) u‖ ≲[b1] m/M := by
  by_cases c : Ev (Core u)
  · have d : Ev (‖pageAt q u - pageAt (dry q) u‖ = 0) :=
      (a.core hp c).mono fun h => by rw [h, sub_self, norm_zero]
    price [d]

  · have r := hp.read a.knob (ev_not.mpr c)
    exact hp.cost (fun p => ‖pageAt q p - pageAt (dry q) p‖) (r.compare r.dry_read)

variable [WC.LightWall] [WC.LightEuler]

omit a in
lemma light_core (hp : On u) (c : Ev (Core u)) : Ev (∀ z, linLight z u = 0) := by
  filter_upwards [hp.spot, hp.showP, c, Auxiliary.realizes, LightBase.inner, deck_light]
    with i s g ci h l k
  intro z
  obtain ⟨r, f⟩ := h z _ s.dom s.half (by rw [s.time, abs_of_pos r0_pos]; linarith [r0_pos])
  have d := f.1.self_of_nhds.derives
  have e := l z _ (k.1 s.deck) (ci.trans (by linarith [r0_pos]))
  rw [g] at d
  refine d.unique ((hasDerivAt_const _ (page lens.bg u)).congr_of_eventuallyEq
    (.of_forall fun t => ?_))
  have j := lens.rep_congr s.dom (show lens.bg + t • light z =ᶠ[𝓝 (lens.back u)] lens.bg from
    e.mono fun x hx => by rw [Pi.add_apply, Pi.smul_apply, hx, Pi.zero_apply, smul_zero, add_zero])
  rw [g] at j
  exact j

lemma response_close [LightLift] (hp : On u) :
    ‖response q u - linLight (weight q) u‖ ≲[b1] M ^ (0.1 : ℝ) := by
  have d : ‖pageAt q u - pageAt (dry q) u - linLight (amp q) u‖ ≲[b1]
      m/M * M ^ (0.1 : ℝ) := by
    by_cases c : Ev (Core u)
    · have e : Ev (‖pageAt q u - pageAt (dry q) u - linLight (amp q) u‖ = 0) := by
        filter_upwards [a.core hp c, light_core hp c] with i h k
        rw [h, sub_self, k, sub_self, norm_zero]
      price [e]
    · exact hp.cost (fun p => ‖pageAt q p - pageAt (dry q) p - linLight (amp q) p‖)
        (hp.read a.knob (ev_not.mpr c)).residual_bound
  have e : Ev ((m/M) * ‖response q u - linLight (weight q) u‖ =
      ‖pageAt q u - pageAt (dry q) u - linLight (amp q) u‖) := by
    filter_upwards [LightLift.linear, hp] with i h p
    rw [← norm_smul_of_nonneg (div_pos m_pos M_pos).le, smul_sub, response, Pi.smul_apply,
      dialSize, smul_inv_smul₀ (div_pos m_pos M_pos).ne', ← (h _ (light_mem p)).map_smul]
    rfl
  price [d, e]

end Entry

variable [GeoExterior] [PairingAPI]

structure Rough (v : Hy (ESU → Phase)) : Prop where
  paper : Ev (Paper {r0} v)
  bound {p : Hy ESU} (hp : On p) : ‖v p‖ ≲[b1] M ^ (-0.1 : ℝ)
  error {p : Hy ESU} (hp : On p) : ‖flaw v p‖ ≲[b1] M ^ (0.3 : ℝ)

lemma slice_sub [UIdx] : ({r0}:Set ℝ) ⊆ sectionTimes :=
  singleton_subset_iff.mpr section_base

lemma On.section_mem (h : On u) : Ev (u ∈ iSlab sectionTimes) :=
  h.mono fun a => ⟨slice_sub a.1, a.2⟩

lemma erased_rough : Rough erased where
  paper := er_ready.mono fun g => (g.actual.paper.mono slice_sub).smul _
  bound {u} hp := by
    simp only [erased, Pi.smul_apply, norm_smul]
    price [er_bound hp]
  error {u} hp := by
    have e : Ev (‖flaw erased u‖ ≤ ‖(√M)⁻¹‖ *
        (‖flawL‖ * ‖page base u‖ * ‖page base u‖)) := by
      filter_upwards [er_ready, hp.section_mem] with i g p
      rw [erased, flaw_smul g.actual.reg p, g.actual.flaw_eq p, norm_smul]
      exact mul_le_mul_of_nonneg_left (flawL.le_opNorm₂ ..) (norm_nonneg _)
    price [e, er_bound hp]

namespace Entry
variable [DeckEnd] (a : Entry q)
include a

lemma ready : Ev (Ready (launch q)) := Charge.ready a.knob

lemma actual : Ev (Actual sectionTimes (pageAt q)) := a.ready.mono fun g => g.actual

lemma response_bound (hp : On u) : ‖response q u‖ ≲[b1] 1 := by
  simp only [response, Pi.smul_apply, Pi.sub_apply, dialSize, norm_smul]
  price [a.diff_bound hp]

omit a in
lemma flaw_pair_bound (x y) :
    ‖flawL x x - flawL y y‖ ≤ ‖flawL‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  rw [show flawL x x - flawL y y = flawL x (x-y) + flawL (x-y) y by
    simp only [map_sub, sub_apply, sub_add_sub_cancel]]
  exact (norm_add_le ..).trans ((add_le_add (flawL.le_opNorm₂ ..)
    (flawL.le_opNorm₂ ..)).trans_eq (by ring))

lemma error (hp : On u) : ‖flaw (response q) u‖ ≲[b1] M ^ (0.3 : ℝ) := by
  have e : Ev (‖flaw (response q) u‖ ≤ ‖(m/M)⁻¹‖ *
      (‖flawL‖ * (‖pageAt q u‖ + ‖pageAt (dry q) u‖) *
        ‖pageAt q u - pageAt (dry q) u‖)) := by
    filter_upwards [a.actual, a.dry_entry.actual, hp.section_mem] with i g k p
    rw [response, flaw_smul (g.reg.sub k.reg) p, flaw_sub g.reg k.reg p,
      g.flaw_eq p, k.flaw_eq p, norm_smul]
    exact mul_le_mul_of_nonneg_left (flaw_pair_bound ..) (norm_nonneg _)

  by_cases c : Ev (Core u)
  · have d : Ev (‖flaw (response q) u‖ ≤ 0) := by
      filter_upwards [e, a.core hp c] with i h k
      rwa [k, sub_self, norm_zero, mul_zero, mul_zero] at h
    price [d]
  · have o := ev_not.mpr c
    have d := (a.bound hp o).add (a.dry_entry.bound hp o)
    refine .trans (.of_le (.of_forall (norm_nonneg _)) e)
      (.trans (.mul (.refl _) (.mul (.mul (.refl _) d) (a.diff_bound hp))) ?_)
    price []

lemma rough : Rough (response q) where
  paper := (a.actual.and a.dry_entry.actual).mono fun h =>
    ((h.1.paper.sub h.2.paper).mono slice_sub).smul _
  bound hp := by price [a.response_bound hp]
  error := a.error

lemma dry_charge :
    Ev (atLaunch arena.cap = atLaunch (launch (dry q))) := by
  filter_upwards [a.dry_entry.knob, a.dry_entry.endpt, DeckEnd.wall] with i k e j
  symm
  refine charges_congr (s := lens) (fun w => ?_)
  have c := chart_shore lens (r0, w)
  have z := c.z.trans (z_boundary ..)
  exact j _ k e (amp_dry _) _ (deck_of c.mem z.ge (by rw [c.time]; exact section_base))
    ((Skin.polar_wall c.mem).mp z)

lemma dry_wall_bound :
    Ev (∀ p ∈ slice r0, ESU.z p = 0 → ‖pageAt (dry q) p - page base p‖ ≤ M^3) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hp => ev_imp.mpr fun hz => ?_
  have c : Ev (¬ Core u) := by
    filter_upwards [hp, hz, show Ev (100*r0 < π/2) by price [Real.pi_pos]] with _ p z s
    have j := lens.chart_half p.2
    unfold Core
    rw [(Skin.polar_wall j.mem).mp (j.z.trans z)]
    exact s.not_ge
  price [a.dry_entry.compare hp c]

end Entry

variable [KV.TractorAPI] [EdgeAPI] [DeckEnd]

lemma zeroEntry : Entry ((1, 0) : Hy Control) := by
  constructor
  · exact .of_forall ⟨⟨zero_le_one, le_rfl⟩, Metric.mem_closedBall_self zero_le_one⟩
  · exact .of_forall rfl

def bgTest [UIdx] (x) := (atLaunch arena.cap).pair x / M

theorem bg_test {x : Hy ChargeVec} (hx : ‖x‖ ≲[bh] 1) :
    bgTest x - value r0 x erased ≺[bh] 1 := by
  obtain ⟨C, c, h⟩ := beta_boundary_bound
  let a := zeroEntry
  have e : Ev (M * |bgTest x - value r0 x erased| ≤ 2/3 * (C*‖x‖*M^3)) := by
    filter_upwards [a.dry_entry.ready, a.dry_charge, er_ready, a.dry_wall_bound]
      with i d eq b hw
    have hp := h d.actual b.actual section_base (pow_nonneg M_pos.le _) hw x
    rw [bgTest, value, eq, d.charge_eq, erased, beta_smul_left, beta_smul_right]
    have ar (s t : ℝ) :
        M * |2/3*s/M - 2/3 * ((√M)⁻¹ * ((√M)⁻¹ * t))| = 2/3 * |s-t| := by
      rw [← mul_assoc (√M)⁻¹, ← sq, inv_pow, Real.sq_sqrt M_pos.le]
      have eq : 2/3*s/M - 2/3 * (M⁻¹*t) = 2/3 * (s-t) / M := by ring
      rw [eq, abs_div, abs_of_pos M_pos, mul_div_cancel₀ _ M_pos.ne', abs_mul]
      norm_num
    rw [ar]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  price [e, hx]

def gapTest [UIdx] (q x) := ((atLaunch (launch q)).pair x - (atLaunch arena.cap).pair x) /
  Sky.Accord.width

lemma beta_c0 :
    ∃ C : ℝ, 0 < C ∧ ∀ {t v w D}, 0 ≤ D → (∀ p ∈ slice t, ‖v p‖ * ‖w p‖ ≤ D) →
      ∀ x, |beta t x v w| ≤ C * ‖x‖ * D := by
  obtain ⟨G, g, h⟩ := gen_bound
  let b X := bil (kernel_bil X)
  have l : IsLinearMap ℝ b := by
    have ll (x y) : IsLinearMap ℝ (fun X => kernel X x y) := by
      unfold kernel on₁ bracket; poly_fam
    constructor
    · intro X Y; ext x y; exact (ll x y).map_add X Y
    · intro r X; ext x y; exact (ll x y).map_smul r X
  let B := LinearMap.toContinuousLinearMap l.mk'
  refine ⟨‖B‖ * G * μ.real univ + 1, by positivity, ?_⟩
  intro t v w D d k x
  rw [beta_eq, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := (‖B‖*(G*‖x‖))*D) ?_).trans
  · rw [add_mul, add_mul]
    exact le_add_of_le_of_nonneg (by apply le_of_eq; ring) (by positivity)
  filter_upwards [aeH] with q hq
  refine ((B _).le_opNorm₂ _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h ..) (norm_nonneg _)))
    (k _ (on_slice hq)) (by positivity) (by positivity)

lemma gap_beta [UIdx] (t v w z) (hv : Reg {t} v) (hw : Reg {t} w) (hz : Reg {t} z) (x) :
    let y := dialSize⁻¹ • (v-w)
    √M * ((value t x v - value t x w) / Sky.Accord.width -
      probePair t x ((√M)⁻¹ • z) y) =
    2/3 * (beta t x (v-z) y + beta t x y (w-z)) := by
  have hy := (hv.sub hw).smul dialSize⁻¹
  intro y
  rw [value, value, probePair, beta_smul_left, beta_smul_right _ _ y,
    beta_sub_left hv hz hy, beta_sub_right hy hw hz,
    beta_smul_right _ _ v, beta_smul_left _ _ _ w, beta_sub_right hv hv hw, beta_sub_left hv hw hw]
  dsimp only [y]
  have p : 0 < √M := Real.sqrt_pos.mpr M_pos
  have s : Sky.Accord.width = √M * dialSize := by
    unfold Sky.Accord.width dialSize
    field_simp [M_pos.ne', p.ne']
    rw [Real.sq_sqrt M_pos.le]
  rw [s]
  field_simp [dial_pos.ne', p.ne']
  ring

lemma Entry.product (a : Entry q) {w : Hy Control} (b : Entry w) :
    Ev (∀ p ∈ slice r0, ‖(pageAt w - page base) p‖ * ‖response q p‖ ≤ M) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  by_cases c : Ev (Core p)
  · filter_upwards [a.core hp c] with i e
    rw [response, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply, e, sub_self, smul_zero, norm_zero, mul_zero]
    exact M_pos.le
  · simp only [Pi.sub_apply]
    price [b.compare hp (ev_not.mpr c), a.response_bound hp]

theorem Entry.gap_test (a : Entry q) {x : Hy ChargeVec} (hx : ‖x‖ ≲[bh] 1) :
    gapTest q x - probePair r0 x erased (response q) ≺[bh] 1 := by
  obtain ⟨C, c, h⟩ := beta_c0
  have e : Ev (|√M * (gapTest q x - probePair r0 x erased (response q))| ≤
      2/3 * (C * ‖x‖ * M + C * ‖x‖ * M)) := by
    filter_upwards [a.ready, a.dry_entry.ready, er_ready, a.dry_charge,
      a.product a, a.product a.dry_entry] with i r d s eq f g
    have t := gap_beta _ _ _ _ (r.actual.reg.atSlice section_base)
      (d.actual.reg.atSlice section_base) (s.actual.reg.atSlice section_base) x
    rw [gapTest, eq, r.charge_eq, d.charge_eq, ← value, ← value, response, erased, pageAt, pageAt, t,
      abs_mul, abs_of_pos (show (0:ℝ)<2/3 by norm_num)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add
      (h M_pos.le f x) (h M_pos.le (fun p hp => ?_) x))) (by norm_num)
    rw [mul_comm]
    exact g p hp
  price [e, hx]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge
