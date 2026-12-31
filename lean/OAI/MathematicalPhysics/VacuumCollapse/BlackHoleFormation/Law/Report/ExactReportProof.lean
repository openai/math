module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Report.ExactReport
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.ExactShiftProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Measuring.MeasureEstimate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Team
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Hearth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePrice
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Input

/-!
# Reporting on a line
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Law.Report
open SmoothBranching SmoothBranching.Extensions
open _root_.Filter _root_.Set Physical
open scoped Topology

/-! ## Calibration and final-rest frame -/

section
open Kerr

variable {d : Backdrop} {L : ℝ}

lemma K_avg (δ : d.Delay L) :
    Tendsto (fun t => d.K t / t) atTop (𝓝 (Model.kappa d.m.final)) := by
  let k := Model.kappa d.m.final
  have decay : Tendsto Kerr.decay atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.01)).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s, hs, e⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((decay.const_mul L).eventually (gt_mem_nhds (by simpa : L * 0 < ε)))).exists
  filter_upwards [eventually_ge_atTop s,
    (tendsto_id.const_mul_atTop (sub_pos.mpr e)).eventually
      (eventually_gt_atTop (|d.K s - k * s| - L * Kerr.decay s * s))] with t ht h
  dsimp only [id] at h
  have t0 := hs.trans_le ht
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, lt_div_iff₀ t0,
    sub_lt_iff_lt_add, div_lt_iff₀ t0]
  obtain ⟨lo, hi⟩ := abs_le.mp (δ.late hs.le ht)
  constructor
  · linear_combination lo + h + neg_le_abs (d.K s - k * s)
  · linear_combination hi + h + le_abs_self (d.K s - k * s)

lemma k_pos (δ : d.Delay L) : 0 < Model.kappa d.m.final := by
  refine (by norm_num : (0 : ℝ) < 1/8).trans_le (ge_of_tendsto (K_avg δ) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [le_div_iff₀ ht]
  linear_combination (δ.increment ht.le).1 - δ.K_zero

variable {S : Scene} {D : Deck S}

lemma round (ok : D.Ok) (δ : d.Delay L)
    (ε) (hε : (0 : ℝ) < ε) :
    ∀ᶠ s in atTop, ∀ n,
      |d.K (D.tau n (s / (Model.kappa d.m.final / D.R))) / s - 1| ≤ ε := by
  let F : Filter (ℝ × sph 2) := comap Prod.fst atTop
  have fst : Tendsto Prod.fst F atTop := tendsto_comap
  let k := Model.kappa d.m.final / D.R
  have pos : 0 < k := div_pos (k_pos δ) ok.R_pos
  let t (p : ℝ × sph 2) := D.tau p.2 (p.1 / k)
  have tall : Tendsto t F atTop := by
    refine tendsto_atTop.mpr fun r => ?_
    obtain ⟨v, hv, hr, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((eventually_ge_atTop r).and (ok.rest_rate 1 zero_lt_one))).exists
    filter_upwards [(fst.atTop_div_const pos).eventually
      (eventually_ge_atTop ((1 + D.R) * v))] with p hp
    exact hr.trans ((D.tau p.2).symm_apply_le.mp
      (((div_le_iff₀ hv).mp (sub_le_iff_le_add.mp (abs_le.mp (h p.2)).2)).trans hp))
  have rate : Tendsto (fun p => p.1 / k / t p) F (𝓝 D.R) := by
    refine Metric.tendsto_nhds.mpr fun _ he => ?_
    filter_upwards [tall.eventually (ok.rest_rate _ (half_pos he))] with p hp
    simpa only [Real.dist_eq, t, OrderIso.symm_apply_apply] using
      (hp p.2).trans_lt (half_lt_self he)
  have rate' : Tendsto (fun p => p.1 / t p) F (𝓝 (Model.kappa d.m.final)) := by
    have j := rate.const_mul k
    rw [show k * D.R = _ from div_mul_cancel₀ _ ok.R_pos.ne'] at j
    refine j.congr fun p => ?_
    rw [← mul_div_assoc, mul_div_cancel₀ _ pos.ne']
  have tune : Tendsto (fun p => d.K (t p) / p.1) F (𝓝 1) := by
    have j := ((K_avg δ).comp tall).div rate' (k_pos δ).ne'
    rw [div_self (k_pos δ).ne'] at j
    refine j.congr' ?_
    filter_upwards [tall.eventually (eventually_gt_atTop _)] with p hp
    exact div_div_div_cancel_right₀ hp.ne' _ _
  have ev := eventually_comap.mp (Metric.tendsto_nhds.mp tune ε hε)
  exact ev.mono fun s hs n => (hs (s, n) rfl).le

end

/-! ## Through the E boundary -/

open SmoothBranching.World SmoothBranching.World.Panel
open scoped Matrix.Norms.Elementwise

lemma dense {s : Trim} (h : s.Good) :
    s.ann ⊆ closure (interior s.ann) := by
  have strict {p} (hp : p ∈ s.phys) (ht : p 0 < 0) (hr : rim < rad (sp p)) :
      p ∈ interior s.ann := by
    have mem : eCoords ∈ 𝓝 p := by
      filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht),
        (continuous_rad.comp continuous_sp).continuousAt.eventually
          (Ioo_mem_nhds hr (h.phys_lt_stop hp))] with q t r
      exact ⟨t.le, r.1.le, r.2.le⟩
    rw [mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.mpr mem]
    exact mem_of_superset (h.neigh_phys hp) s.phys_subset
  have time {p} (hp : p ∈ s.phys) (hr : rim < rad (sp p)) :
      p ∈ closure (interior s.ann) := by
    have f : Tendsto (fun t => tx t (sp p)) (𝓝[<] (p 0)) (𝓝 p) := by
      simpa [ContinuousWithinAt] using
        (continuous_id.tx (continuous_const (y := sp p))).continuousWithinAt
        (x := p 0) (s := Iio (p 0))
    refine mem_closure_of_tendsto f ?_
    filter_upwards [self_mem_nhdsWithin, f.eventually
      (eventually_nhdsWithin_iff.mp (h.neigh_phys hp))] with t ht good
    have t0 := ht.trans_le hp.1.1
    exact strict (good (tx_mem_eCoords.mpr ⟨t0.le, hp.1.2⟩)) t0 (by rwa [sp_tx])
  intro p hp
  let θ := angle (sp p)
  let f (r : ℝ) := tx (p 0) (r • θ)
  have θ1 : rad θ = 1 := rad_angle _
  obtain ⟨lo, hi⟩ := h.bound hp.1.1 θ1
  have maps : MapsTo f (Ioo rim (s.r (p 0, θ))) (closure (interior s.ann)) := by
    intro r hr
    have pos := rim_pos.trans hr.1
    have rad' : rad (r • θ) = r := by rw [rad_smul, θ1, mul_one, abs_of_pos pos]
    unfold f
    refine time ⟨?_, ?_⟩ (by rw [sp_tx, rad']; exact hr.1)
    · rw [tx_mem_eCoords, mem_annulus, rad']
      exact ⟨hp.1.1, hr.1.le, hr.2.le.trans hi⟩
    · rw [RadGraph.gap_tx, rad', angle_smul pos, angle_angle]
      exact sub_neg.mpr hr.2
  have m := maps.closure (continuous_const.tx (continuous_id.smul continuous_const))
  have lt : rim < radiusAt 1 := by simpa using radiusAt_strictMono zero_lt_one
  rw [closure_Ioo (lt.trans lo).ne, closure_closure] at m
  have u := m (x := rad (sp p)) ⟨hp.1.2.1, sub_nonpos.mp hp.2⟩
  simpa [f, θ, rad_smul_angle] using u

private lemma jet {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set (V 4)} {p} (hp : p ∈ closure (interior s))
    {f g : V 4 → Y} (cf : ContDiffAt ℝ 1 f p) (cg : ContDiffAt ℝ 1 g p)
    (e : EqOn f g s) :
    fderiv ℝ f p = fderiv ℝ g p :=
  tendsto_nhds_unique_of_frequently_eq
    (cf.continuousAt_fderiv one_ne_zero) (cg.continuousAt_fderiv one_ne_zero)
    ((mem_closure_iff_frequently.mp hp).mono
      fun _ h => (e.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp h)).fderiv_eq)

lemma agrees {k : ℕ} {c : ADS.Star.Core}
    (hc : CoreOut.Cert k c) (h : (Line.trim c).Good)
    {p} (hp : p ∈ (Line.trim c).ann) :
    ContDiffAt ℝ 1 c.repaired p ∧ c.repaired p = c.ge p ∧
      fderiv ℝ c.repaired p = fderiv ℝ c.ge p := by
  obtain ⟨s, top, f, _, wide⟩ := hc.fills
  have w := wide _ hp.1.1 _ (rad_angle (sp p))
  have sp : p ∈ s.ann := ⟨hp.1, sub_nonpos.mpr ((sub_nonpos.mp hp.2).trans w.2.le)⟩
  have cd := (f.region _ sp).self_of_nhds.1.of_le
    (le_add_self : 1 ≤ (k : WithTop ℕ∞) + 1)
  refine ⟨cd, hc.agrees hp.1 hp.2, jet (dense h hp) cd
    ((hc.reg_ge _ hp.1.1).1.of_le (by decide)) ?_⟩
  exact fun x hx => hc.agrees hx.1 hx.2

lemma placement {a : Hearth} {b : Beacon} {c : Case a b} {x B C}
    (ok : c.OK x B C) :
    Line.Placement (S := c.scene) a.c c.s.seat.panel where
  chart := ok.ready.seat.chart_panel
  iso := ok.ready.seat.iso_panel
  core hp := by
    obtain ⟨⟨e, _⟩, w⟩ := ok.ready.incidence.roomE hp
    exact ⟨ok.ready.seat.source_panel hp, ⟨e, w⟩,
      (and_iff_left w).trans ((c.scene.D_early e).trans (ok.ready.panel_E0 hp))⟩

variable {t : Team} (ok : t.OK) {y} (hy : y ∈ t.disk)
include ok hy

lemma base [Graph.SpeedAPI] [Pulse.Old.AddressAPI] : (t.line y).Base := by
  obtain ⟨k, _, cert⟩ := ok.cert
  have s := ok.success
  have premium := s.premium
    ((ok.hearth.addr_iso cert.toClean).bij.mapsTo (ok.unit hy))
  refine ⟨?_, s.ρ_pos, s.market.pos, ?_, s.market.bill_positiveSteps premium,
    ok.beacon, s.market, premium, s.range⟩
  · have smooth := ok.hearth.fuel.payload.smooth
    refine Lor.regular_of_locally reg_flat isOpen_interior fun _ hp => ?_
    obtain ⟨lo, hi⟩ := i_iff.mp (interior_subset hp)
    obtain ⟨U, mem, reg⟩ := regular_near (smooth _ lo (hi.trans zero_le_one))
    exact ⟨U, mem, reg.of_le (by decide)⟩
  · exact lt_of_not_ge fun n => s.fast.not_ge
      ((div_nonpos_of_nonneg_of_nonpos (mul_pos (by norm_num) s.ρ_pos).le n).trans
        (by norm_num))

omit hy in
lemma embedded {h} (hh : t.atGap y h ∈ t.dom) : (t.line y).Embedded h := by
  have a := ok.each _ hh
  have i := a.ready.isoI
  have j := a.restored.iso.comp (i.maps (fun _ hx => Scene.dawnR _ (i.mapsTo hx)))
  exact ⟨j.of_le (by decide), rfl, fun _ => rfl, a.sight.signal⟩

variable {C L} (on : t.On {d | Gauge C L d})
include on

lemma ready (bounded : ∀ h ∈ Ioo 0 (t.width y), (t.line y).Bounded h)
    {h} (hh : h ∈ Ico 0 (t.width y)) : (t.line y).Ready h := by
  have dom := ok.dom hy hh
  have δ := (on _ dom).delay
  have late := Calibration.lateGap ok hy hh
  exact ⟨embedded ok dom,
    eq_univ_of_forall fun _ => late.dom _ _,
    Calibration.Late.depth _ δ,
    div_pos (k_pos δ) late.ok.R_pos,
    round late.ok δ,
    fun pos => bounded _ ⟨pos, hh.2⟩⟩

def zone (t : Team) (y) (h) :=
  let c := t.sample y h
  Line.zone c.deck c.p c.d

lemma context [Team.LocatedAPI] {p : (t.line y).Patch}
    (cross : ∀ x ∈ p.set, let s := (t.line y).s 0
      s.g.pos s.R x.val (p.τ x) ∈ zone t y 0) :
    (t.line y).Context (t.l - t.plan.C y) (t.width y) p := by
  obtain ⟨k, _, cert⟩ := ok.cert
  have w := ok.hearth.fuel.payload.toWear
  refine ⟨fun _ m g => agrees cert w.trim ⟨m, g⟩, w, ok.success.soundings,
    L, t.a.R, zone t y, ?_, cross⟩
  intro h hh
  have mem : t.atGap y h ∈ t.dom :=
    ⟨⟨sub_lt_iff_lt_add'.mp hh.1, lt_sub_iff_add_lt'.mp hh.2⟩, hy⟩
  rw [← (ok.route.matchAP _ mem).length]
  refine ⟨embedded ok mem, ?_⟩
  have a := ok.each _ mem
  have g := on _ mem
  let c := t.sample y h
  refine Line.Realized.mk c.deck c.p c.d c.s.seat.panel c.σ
    ⟨a.ready.deck, a.ready.vacuum, a.proper.separated, placement a,
      rfl, g.valid, ⟨_, g.horizon⟩, g.delay,
      fun pos => a.sight.seen_gap (le_add_of_nonneg_right pos), ?_⟩
  rintro rfl
  unfold c Team.sample Team.atGap
  rw [add_zero]
  exact Team.LocatedAPI.located t ok y hy

omit ok hy on

public theorem provider [Graph.SpeedAPI] [Pulse.Old.AddressAPI] [Chamber.API]
    [Calibration.MidAPI] [Lor.PathTheory] [Lor.PushAPI] [Lor.GeoAPI] [Deck.API]
    [Backdrop.DelayAPI] [Kerr.HorizonAPI]
    [Team.LocatedAPI] [Line.ArcAPI] [Measuring.API] : API where
  result := by
    obtain ⟨U, u, meas⟩ := Measuring.API.result
    obtain ⟨C, _, horizon⟩ := Backdrop.eventually_horizon
    obtain ⟨L, delay⟩ := Backdrop.DelayAPI.delay
    have g : ∀ᶠ d in Backdrop.general, Gauge C L d := by
      have pos : (0 : ℝ) < 0.00000001 := by norm_num
      filter_upwards [Backdrop.eventually_valid 40 pos, horizon, delay]
        with _ v h d using ⟨v, h, d⟩
    refine ⟨_, inter_mem u (Backdrop.spinning_le g), ?_⟩
    intro t ok app y hy
    have on : t.On {d | Gauge C L d} := fun z hz => (app z hz).2
    have w := ok.width_pos hy
    have z := on _ (ok.dom hy (left_mem_Ico.mpr w))
    obtain ⟨seg, p, patch, cross⟩ := Calibration.segment ok hy z.horizon z.delay
    have b := base ok hy
    obtain ⟨bound, band, finish⟩ := meas t ok (fun x h => (app x h).1) y hy seg b
    obtain ⟨H, h, T, τ, exact'⟩ := Line.exists_exact b band
      (shiftable ok hy on b) (half_pos w)
      (fun _ k => ready ok hy on bound ⟨k.1, k.2.trans_lt (half_lt_self w)⟩)
    have lt := h.trans_lt (half_lt_self w)
    obtain ⟨reg, v⟩ := finish H T τ p lt exact' patch
    exact ⟨⟨reg, H, T, τ, p, lt,

      context ok hy on cross, exact', patch, Line.ArcAPI.arises reg exact' patch, v⟩, bound⟩

end Law.Report
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Law.Report.provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
