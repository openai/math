module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Recurrence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.SceneAj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.CollectionProof

/-!
# Producing the expansion gate hypotheses

* Tangent: `gateReady_of_scene`. Use Scene geometry (in particular,
  finite pasts on the strict pre side), with an extra argument at
  the close-by spacelike gate: trapped trajectories still stay in the
  closed pre side by the one-sided escape property, and now convergence
  to the sink is impossible because it lies outside the gate.
* Creased: `gateReady_of_pin`. No two-boundary issue here; use the
  core annulus and its enlargements directly. Attraction from `Reach`
  (single pin is the only trapped null ray and approximable by the clear case).

In both, between spacelike boundaries we have robust outflow; the
actual `Region` and its plateau cutoff come from the `exists_gateChoice`
lemma with these geometries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false

noncomputable section

open Set Filter BaseStation ECore World Gate Gate.Auxiliary
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable [Target] [BaseStation] [BiGauge] [ECore] [he : EBase]
include he

private lemma radial : ∀ x, rad (sp x) = rim →
    (Cone.ofSlice (e x)).temporal (grad (fun y => rad (sp y)) x) := by
  intro x hx v hv hne
  have h := EBase.radial x (by rw [radClock_eq_zero.mpr hx]; exact ⟨le_rfl, zero_le_one⟩)
    v hv hne
  rw [fderiv_apply_eq_sum_pd] at h
  rw [dotProduct_comm]
  exact h

private lemma lower : ∀ t z, rad z = 1 → rim ≤ Γ.r (t, z) := by
  intro t z hz
  exact calc
    rim = radiusAt 0 := radiusAt_zero.symm
    _ ≤ radiusAt 1 := radiusAt_strictMono.monotone zero_le_one
    _ ≤ radiusAt 1 + clearance := le_add_of_nonneg_right EBase.clearance_pos.le
    _ ≤ Γ.r (t, z) := EBase.lower t z hz

variable [BaseOK] [DampingAPI]

private theorem assemble
    (reg : Γ.Reg 1 univ) (per : Function.Periodic Γ.r (P, 0))
    (upper : ∀ t z, rad z = 1 → Γ.r (t, z) ≤ 0.2)
    (outflow : Γ.Outflow e univ)
    {rays : Set ((ℝ → V 4) × ℝ)} (source : (pin, 0) ∈ rays)
    (geometry : CoreGeometry P K e rays)
    (damping : ∀ γ χ, (γ, χ) ∈ rays → Damped (order Target.r + 4) P e BiGauge.e γ χ)
    (gate : ∀ w : ℝ, 0 < w → ∃ G, GateFit P e Γ pin G w ∧ ∃ a > 0,
      Collects e {x : V 4 | rim - a ≤ rad (sp x) ∧ G.gap x ≤ a} {(pin, 0)}) :
    GateReady := by
  have pg : BiPer P e := ⟨BaseOK.period_e, EBase.per⟩
  have ramps := DampingAPI.ramps_annulus BaseOK.P_pos rim_pos (s := 0.2)
    (by norm_num) reg (RadGraph.periodic_gap per)
    (fun t z hz => ⟨lower t z hz, upper t z hz⟩) pg EBase.cd.continuous EBase.sliced
    radial outflow
  have cd : ContDiff ℝ 2 e := EBase.cd.of_le
    (by exact_mod_cast (show 2 ≤ reserve Target.r from by unfold reserve; omega))
  refine ⟨⟨rays, ⟨by unfold order; omega, BaseOK.P_pos, pg, ⟨EBase.time_s, EBase.per_s⟩,
    cd, EBase.smooth, EBase.sliced, source, geometry, ramps, damping⟩⟩, reg, fun w hw => ?_⟩
  obtain ⟨G, fit, a, ha, collects⟩ := gate w hw
  have near (t z) (hz : rad z = 1) : G.r (t, z) ≤ Γ.r (t, z) + w / 2 := by
    linarith only [(abs_lt.mp (fit.near t z hz)).2, hw]
  obtain ⟨R, choice, plateau⟩ := exists_gateChoice BaseOK.P_pos rim_pos le_rfl hw reg lower
    fit.reg (RadGraph.periodic_gap fit.per)
    (fun t z hz => (near t z hz).trans (add_le_add_left (upper t z hz) _))
    near BaseOK.period_e EBase.cd.continuous EBase.sliced fit.strict
    (fun t => ⟨(geometry.mem _ _ source t).1, (fit.post t).le⟩) ha collects
  exact ⟨G, R, fit, fun v hv b hb => { choice with
    in_collar := choice.in_collar.trans (Metric.thickening_mono hv _)
    inflow := fun x hx hi => (choice.inflow x hx hi).trans_le hb }, plateau⟩

section Tangent

open SceneData (s)

public theorem gateReady_of_scene
    [Graph.SpeedAPI] [Graph.Scene.RecurrenceAPI] [Graph.Scene.AjAPI]
    [SceneData] [SceneOK]
    (srcDamp : Damped (order Target.r + 4) P e BiGauge.e pin 0)
    (sinkDamp : Damped (order Target.r + 4) P e BiGauge.e s.sinkPt s.χ) :
    GateReady := by
  have h := SceneOK.valid
  have eq : pin = s.pinPt := funext fun t => by
    rw [pin, SceneOK.pin]
    exact tx_sp (s.pinPt t)
  have mem (x : V 4) (hx : Γ.gap x = 0) : x ∈ K :=
    ⟨(lower _ _ (rad_angle _)).trans (sub_eq_zero.mp hx).ge, hx.le⟩
  have either {γ χ} (hγ : (γ, χ) ∈ s.rays) :
      γ = s.pinPt ∧ χ = 0 ∨ γ = s.sinkPt ∧ χ = s.χ := by
    simpa [Graph.Scene.rays] using hγ
  refine assemble h.reg h.Γ_period
    (fun t z hz => (h.bounds _ hz).2.le.trans (by norm_num [stop]))
    h.outflow (rays := s.rays) (eq ▸ Or.inl rfl) ?_ ?_ ?_
  · refine ⟨(finite_singleton _).insert _, ?_, h.hamilton, ?_, ?_⟩
    · rintro _ (rfl|rfl) _ (rfl|rfl) hne t
      · exact (hne rfl).elim
      · exact h.pinPt_ne t
      · exact (h.pinPt_ne t).symm
      · exact (hne rfl).elim
    · intro _ _ hγ t
      rcases either hγ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem _ (h.gap_pinPt t)
      · exact mem _ (h.gap_sinkPt t)
    · exact fun p hp ht hk => h.collects p hp ht fun t =>
        ⟨h.inner_mem.2.le.trans (hk t).1, (hk t).2⟩
  · intro _ _ hγ
    rcases either hγ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact eq ▸ srcDamp
    · exact sinkDamp
  · intro w hw
    obtain ⟨G, hg⟩ := Graph.Scene.AjAPI.gate h w hw
    obtain ⟨a, ha, esc⟩ := hg.escape
    obtain ⟨b, hb, hb'⟩ := exists_between
      (lt_min (lt_min ha (sub_pos.mpr h.inner_mem.2)) (hg.excludes 0))
    rw [lt_min_iff, lt_min_iff] at hb'
    rw [eq]
    refine ⟨G, hg.toGateFit, b, hb, fun p hp ht hk => ?_⟩
    have lo (t) := (le_sub_comm.mp hb'.1.2.le).trans (hk t).1
    have hi := esc p hp ht fun t => ⟨lo t, (hk t).2.trans hb'.1.1.le⟩
    obtain ⟨γ, χ, hγ, lim⟩ := h.collects p hp ht fun t => ⟨lo t, hi t⟩
    rcases either hγ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, rfl, lim⟩
    exfalso
    -- Sample later periods; pulled back to time zero the limiting point
    -- at the sink has gate gap > b, impossible.
    let t (n : ℕ) : ℝ := n * P
    have ht' : Tendsto t atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const BaseOK.P_pos
    have shift (n : ℕ) : s.sinkPt (t n) = s.sinkPt 0 + n • tx P 0 := by
      induction n with
      | zero => simp [t]
      | succ n ih =>
        rw [show t (n + 1) = t n + s.P from by
          unfold t
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          rfl]
        rw [h.sinkPt_shift, ih, succ_nsmul, add_assoc]
        rfl
    have hlim : Tendsto (fun n => p (t n) - n • tx P 0) atTop (𝓝 (s.sinkPt 0)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact (lim.comp ht').congr' (.of_forall fun n => by
        simp only [Function.comp_apply, shift, dist_eq_norm_sub, sub_sub,
          add_comm (s.sinkPt 0)])
    have hn : sp (s.sinkPt 0) ≠ 0 :=
      rad_pos_iff.mp (rim_pos.trans_le (mem _ (h.gap_sinkPt 0)).1)
    refine hb'.2.not_ge (le_of_tendsto ((hg.reg.cd_gap trivial hn).continuousAt.tendsto.comp
      hlim) (.of_forall fun n => ?_))
    rw [Function.comp_apply, ((RadGraph.periodic_gap (P := P) hg.per).nsmul n).sub_eq]
    exact (hk _).2

end Tangent

section Creased

local notation "outer" => stop + 2 * clearance -- core boundary

public theorem gateReady_of_pin [Geometry.ReachAPI] [StopCore]
    (strict : ∀ x, rad (sp x) = outer →
      (Cone.ofSlice (e x)).temporal (grad (fun y => rad (sp y)) x))
    (inside : ∀ t, rad (src t) ∈ Ioo rim (outer))
    {a b : ℝ} (lo : a < rim) (hi : outer < b)
    (setup : Geometry.Setup e a b)
    (pinned : Geometry.Pinned e a b P pin)
    (ham : ∃ ξ, Hamilton P (fun x => (e x)⁻¹) (grad fun x => (e x)⁻¹) pin ξ 0)
    (damp : Damped (order Target.r + 4) P e BiGauge.e pin 0) :
    GateReady := by
  have eq : Γ = RadGraph.const (outer) := by
    cases hg : Γ with
    | mk r =>
      have hr : r = fun _ => outer := funext fun z => by
        simpa only [hg] using (StopCore.eq z)
      exact congrArg RadGraph.mk hr
  have hro : rim < outer := (inside 0).1.trans (inside 0).2
  have reg : Γ.Reg ∞ univ := eq.symm ▸ RadGraph.reg_const (rim_pos.trans hro)
  have per : Function.Periodic Γ.r (P, 0) := by rw [eq]; exact fun _ => rfl
  have post (t) : Γ.gap (pin t) < 0 := by
    rw [eq, RadGraph.gap_const, pin, sp_tx, sub_neg]
    exact (inside t).2
  obtain ⟨c, hc, h⟩ := exists_between (lt_min (sub_pos.mpr lo) (sub_pos.mpr hi))
  have col : Collects e {x : V 4 | rim - c ≤ rad (sp x) ∧ Γ.gap x ≤ c} {(pin, 0)} := by
    rw [eq]
    obtain ⟨_, hh⟩ := ham
    intro p hp ht hk
    refine ⟨_, _, rfl, setup.attract BaseOK.P_pos BaseOK.period_e hh.smooth.continuous
      hh.shift pinned hp ht (fun t => ?_)⟩
    obtain ⟨l, r⟩ := hk t
    rw [RadGraph.gap_const] at r
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
    exact ⟨by linarith only [h₁, l], by linarith only [h₂, r]⟩
  have eqn {γ χ} (h : (γ, χ) ∈ ({(pin, 0)} : Set ((ℝ → V 4) × ℝ))) :
      γ = pin ∧ χ = 0 := Prod.mk.inj h
  refine assemble (reg.of_le (by decide)) per
    (fun _ _ _ => (StopCore.eq _).le.trans StopCore.lt.le)
    (eq.symm ▸ RadGraph.outflow_const strict) (rays := {(pin, 0)}) rfl ?_ ?_ ?_
  · refine ⟨finite_singleton _, ?_, ?_, ?_, ?_⟩
    · rintro _ rfl _ rfl hne
      exact (hne rfl).elim
    · intro _ _ hγ
      obtain ⟨rfl, rfl⟩ := eqn hγ
      rwa [neg_zero]
    · intro _ _ hγ t
      obtain ⟨rfl, rfl⟩ := eqn hγ
      exact ⟨by simpa [pin] using (inside t).1.le, (post t).le⟩
    · exact fun p hp ht hk => col p hp ht (fun t =>
        ⟨(sub_le_self _ hc.le).trans (hk t).1, (hk t).2.trans hc.le⟩)
  · intro _ _ hγ
    obtain ⟨rfl, rfl⟩ := eqn hγ
    exact damp
  · intro w hw
    refine ⟨Γ, ⟨reg, per, fun _ _ _ => hro.trans_le (StopCore.eq _).ge, ?_, post,
      fun _ _ _ => by rw [sub_self, abs_zero]; positivity⟩, c, hc, col⟩
    rw [eq]
    intro x hx
    rw [RadGraph.grad_gap_const]
    exact strict _ (sub_eq_zero.mp hx)

end Creased

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
