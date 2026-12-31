module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.GateReport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Setup.CalEGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Isolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.GateGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.GateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Ray

/-!
# Verifying gate geometry in calibration

There are two kinds of stationary geometry. Both contain a pin:
a periodic bicharacteristic with zero frequency rate. In
closed-zone geometry one also has a second trapped ray,
and one needs a gate separating these rays (see
`Merger.gateReady_of_scene`). In crease geometry we use
`Merger.gateReady_of_pin`, in particular converting projective
tangency to the hypotheses there.

In both cases the rates are small, so the damping test in the
station design gives the needed strict attenuation on all the
trapped rays, through all required prolongation orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

noncomputable section

section

open Set Filter
open scoped Matrix ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open Bichar in
private lemma hamilton {g : Met} {P : ℝ} {K : Set (V 3)} {a : Phase}
    (h : Pin.Tangency g P K a) (hg : shift P g = g) :
    ∃ k, Gate.Hamilton P (fun x => (g x)⁻¹) (grad fun x => (g x)⁻¹) (event g 0 a) k 0 := by
  have hr (t) := (h.stays t).lives
  have he : ray g 0 a P = a := by
    have hm := (div_eq_one_iff_eq (hr P).rad_pos.ne').mp h.neutral
    exact (normed_eq (hm.symm.trans h.unit)).symm.trans h.fixed
  have hp : Function.Periodic (ray g 0 a) P := fun t => by
    have he' := ray_shift P g 0 a t
    rw [hg, zero_add] at he'
    rw [← (hr P).comp (hr _), he, ← he']
  exact ⟨_, Gate.hamilton_event hr hg hp⟩

open World Merger BaseStation ECore

private lemma interior_rim {x : V 3} (hx : x ∈ interior annulus) : rim < rad x := by
  have h : Tendsto (fun r : ℝ => r • x) (𝓝 1) (𝓝 x) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 1)).smul (tendsto_const_nhds (x := x)))
  obtain ⟨r, hr, hr0, hrx⟩ := ((frequently_lt_nhds (1 : ℝ)).and_eventually
    ((eventually_gt_nhds zero_lt_one).and (h.eventually (mem_interior_iff_mem_nhds.mp hx)))).exists
  exact (show rim ≤ rad (r • x) from hrx.1).trans_lt <| by
    rw [rad_smul, abs_of_pos hr0]
    exact mul_lt_of_lt_one_left (rim_pos.trans_le (interior_subset hx).1) hr

section ordinary

variable [Target] [BaseStation] [BiGauge] [ECore]

private def Damps (S : ℕ) : Prop :=
  ∀ (χ : ℝ), 0 ≤ χ → χ ≤ 0.001 / S → ∀ γ : ℝ → V 4,
    (∀ t, rad (sp (γ t)) ∈ Icc rim stop ∧ Γ.gap (γ t) ≤ 0) →
    Gate.Auxiliary.Damped (order Target.r + 4) P e BiGauge.e γ χ

section geometry
variable [Gate.Auxiliary.DampingAPI] [EBase] [BaseOK] {S : ℕ}

private lemma closedGeometry [Graph.SpeedAPI] [Graph.Scene.RecurrenceAPI] [Graph.Scene.AjAPI]
    [SceneData] (hsc : SceneStamp S) (hd : Damps S) : GateReady := by
  have := hsc.scene
  have h := SceneOK.valid
  have hr {x : V 4} (hx : Γ.gap x = 0) : rad (sp x) ∈ Icc rim stop ∧ Γ.gap x ≤ 0 := by
    refine ⟨?_, hx.le⟩
    rw [sub_eq_zero.mp hx]
    exact Ioo_subset_Icc_self (h.bounds _ (rad_angle _))
  refine gateReady_of_scene (hd _ le_rfl (by positivity) _ (fun t => hr ?_))
    (hd _ h.dynamics.chi_pos.le hsc.slow.le _ fun t => hr (h.gap_sinkPt t))
  rw [pin, SceneOK.pin]
  exact show Γ.gap (tx _ _) = 0 from (tx_sp (SceneData.s.pinPt t)).symm ▸ h.gap_pinPt t

variable [Geometry.ReachAPI] [Pin.IsolationAPI] [StopCore] [Issue] [PinChoice]

open Bichar in
private lemma creaseGeometry {env : Env} {s : Shell} {i j : Ha.Setup}
    {u v : ℕ → Ground (EAlg.Ten ℝ)}
    (h : Stamp true env s i j u v) (hd : Damps S) : GateReady := by
  obtain ⟨a, _, ht, _, eq⟩ := h.pin
  rw [h.cageC rfl] at ht
  have per : shift P e = e := funext BaseOK.period_e
  have hr (t) : src t ∈ interior annulus := by
    rw [eq, pRay_fst]
    have hm := (ht.enclosed.stays t).finish
    simpa [Pin.cage] using hm
  have hr' (t) : rad (src t) ∈ Icc rim stop := show src t ∈ annulus from interior_subset (hr t)
  have ep : pin = event e 0 a := funext fun t => by rw [pin, eq]; rfl
  have ho : stop < stop + 2 * clearance := by linarith only [EBase.clearance_pos]
  have ho' : stop + 2 * clearance < 0.202 := by unfold stop; linarith only [h.small]
  have hlo : 0.114 < rim := by norm_num [rim]
  have hi : 0.182 ≤ stop := by norm_num [stop]
  refine gateReady_of_pin (h.radial _ (.inr ⟨hi.trans ho.le, ho'.le⟩))
    (fun t => ⟨interior_rim (hr t), (hr' t).2.trans_lt ho⟩)
    hlo ho' h.setup ?_ (ep.symm ▸ hamilton ht per) (hd _ le_rfl (by positivity) _ fun t => ?_)
  · rw [ep]
    have wide := Pin.IsolationAPI.widen_shell (a := rim) (b := stop) ht h.setup BaseOK.P_pos per
      (by norm_num) hlo.le (ho.trans ho').le (fun _ hx => h.radial _ (Or.imp
        (fun l => ⟨l.1, l.2.trans (by norm_num [rim])⟩)
        (fun r => ⟨hi.trans r.1, r.2⟩) hx))
    exact Pin.IsolationAPI.pinned wide h.setup BaseOK.P_pos per
  · rw [pin, RadGraph.gap, StopCore.eq, sp_tx, sub_nonpos]
    exact ⟨hr' t, (hr' t).2.trans ho.le⟩

end geometry

/-! ## Ray attenuation -/

open Stab EAlg EAlg.Reduced

section damping

variable [EBase] [Gate.Einstein.NFAPI]

omit [Gate.Einstein.NFAPI] in
private lemma cd : ContDiff ℝ 2 e := EBase.cd.of_le
  (by exact_mod_cast (show 2 ≤ reserve Target.r from by unfold reserve; omega))

open Gate.Auxiliary Gate.Einstein in
private lemma constraint (x) :
    PDE.Ein.C BiGauge.e ge x =
      Gate.Einstein.constraint (stationSample e BiGauge.e x) := by
  have he : ge = Gate.Einstein.phys stationScale (pack ∘ e) := by
    funext y
    rw [Gate.Einstein.phys, Function.comp_apply, full_pack (EBase.sliced y).isSymm]
    simp [ge, expanding, stamp, stationScale]
  rw [he]
  exact NFAPI.C_eq _ _ ((differentiableAt_const _).mul (differentiableAt_apply ..))
    (pack.differentiableAt.comp x (cd.contDiffAt.differentiableAt (by decide)))

variable [SiteCore] [SiteData] [ReducedAPI]

/-- From a calibrated duet, damping for use along stationary rays. -/
public lemma damp_duet [Cusp.Engine]
    {lab : Env} {laser : Bool} {s : Show lab.θ}
    (hs : Duet lab laser s)
    (base : ‹BaseStation› = Cyl.station s.site.p s.site.g)
    (gaugeE : BiGauge.e = s.east.localS.uncurry) :
    ∃ d : V 4 → Energies, Function.Periodic d (tx P 0) ∧ ContDiff ℝ 1 d ∧
      ∀ x : V 4, rad (sp x) ∈ Icc rim stop → x ∉ s.east.senders →
        Damped (BiGauge.e x) (ten (e x))
          (Gate.Einstein.constraint (Gate.Auxiliary.stationSample e BiGauge.e x)) (WJ.j1 d x) := by
  obtain ⟨d, per, reg, damp⟩ := hs.shielded.east.guard.damped
  have per_eq : s.P = P := by rw [hs.story.period, base]; rfl
  rw [per_eq] at per
  refine ⟨d, per, reg, fun x r silent => ?_⟩
  have range : rad (sp x) ∈ Ioo 0.123 s.cap := by
    rw [hs.story.cap]
    exact Icc_subset_Ioo (by norm_num [rim]) (by norm_num [stop]) r
  have mem := Ioo_subset_Icc_self range
  have cube := Ha.ke_cube (by rw [hs.story.cap]; norm_num) mem
  have eq : Ha.met s.v =ᶠ[𝓝 x] e := by
    have r' : rad (sp x) ∈ Icc 0.114 0.202 :=
      Icc_subset_Icc (by norm_num [rim]) (by norm_num [stop]) r
    rw [base]
    filter_upwards [Cyl.extendE_germ r',
      (continuous_rad.comp continuous_sp).continuousAt.eventually
        (isOpen_Ioo.mem_nhds range)] with y hy ry
    exact ((hy _).trans (hs.story.mantle.e _ (Ioo_subset_Icc_self ry))).symm
  have ex : decode (s.v.uncurry x) = e x := eq.self_of_nhds
  have diff : DifferentiableAt ℝ s.v.uncurry x := by
    have hc := encode_cd cd.contDiffAt (sliced_entry (EBase.sliced x)).ne'
    refine (hc.differentiableAt (by decide)).congr_of_eventuallyEq (eq.mono fun y hy => ?_)
    exact (encode_decode _).symm.trans (congrArg encode hy)
  have hd := damp x mem
  rw [(Ha.Setup.expand_env s.xi s.v cube silent).eq_of_nhds,
    Ha.Setup.expand_C s.xi cube silent diff (hs.union.studio.good _ _ mem)] at hd
  have hc : PDE.Ein.C _ (expanding 0 (Ha.met s.v)) x = PDE.Ein.C BiGauge.e ge x :=
    PDE.Ein.C_congr (EventuallyEq.of_eq gaugeE.symm) (eq.mono fun _ hy =>
      congrArg (_ • ·) hy)
  rw [← ex, decode, map_smul, ten_mat, damped_smul (Real.exp_pos _),
    ← constraint, ← hc, gaugeE]
  exact hd

variable [BaseOK] [Issue] [PinChoice] [GateDampedAPI]

private lemma damping [Cusp.Engine]
    {crease : Bool} {env lab : Env} {s : Show lab.θ} {i : Ha.Setup} {u v}
    (h : Stamp crease env s.site.shell i s.east u v)
    (hs : Duet lab true s)
    {S : ℕ} (hS : order Target.r + 5 ≤ S) :
    Damps S := by
  intro χ lo hi γ hγ
  have lb : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  have ub : (↑(order Target.r + 4 : ℕ) : ℝ) + 1/2 ≤ S := by
    have : (order Target.r : ℝ) + 5 ≤ S := by exact_mod_cast hS
    push_cast
    linarith only [this]
  have small := (le_div_iff₀' (zero_lt_one.trans_le lb)).mp hi
  obtain ⟨d, per, reg, damp⟩ := damp_duet hs h.base h.gaugeE
  refine gate_damped BaseOK.P_pos ?_
    (lt_of_le_of_lt ((mul_le_mul_of_nonneg_right ub lo).trans small) (by norm_num))
    BaseOK.period_e EBase.time_s per ?_
  · rw [abs_of_nonneg lo, ← one_mul χ]
    exact ((mul_le_mul_of_nonneg_right lb lo).trans small).trans (by norm_num)
  intro t x
  refine ⟨cd.contDiffAt, Eventually.of_forall EBase.sliced,
    (EBase.smooth.of_le (by decide)).contDiffAt, reg.contDiffAt, ?_⟩
  obtain ⟨r, gap⟩ := hγ t
  have silent := (h.quiet x r.1 (gap.trans (by linarith only [EBase.clearance_pos]))).1
  exact damp x r silent

end damping

end ordinary

/-! ## Release -/

open Stab EAlg.Reduced Ultra

public theorem prove_gate
    [Target] [ELog] [Device] [Running] [Fork] [Program] [CoreSeed] [CPU.Annual]
    [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stage] [Gear.Climate]
    [Bench] [Stock] [Scope] [Venue]
    [EReport] [ESeal] [EScene]
    [Gate.Auxiliary.DampingAPI] [Gate.Einstein.NFAPI] [ReducedAPI] [GateDampedAPI]
    [Graph.SpeedAPI] [Graph.Scene.RecurrenceAPI] [Graph.Scene.AjAPI]
    [Geometry.ReachAPI] [Pin.IsolationAPI]
    [Display] [Channel] [TransmissionChannel] :
    GateOK where
  ev := by
    have hS : Ev (order Target.r + 5 ≤ Param.S) := by
      exact ((Ultra.Std.const (k := 0) (order Target.r + 5)).lt_giant (l := 2000) (by decide)).mono
        fun h => h.le.trans (Nat.le_succ _)
    have hscene : Ev (Fork.crease = false → ∃ d : SceneData,
        @SceneStamp _ ELog.base ELog.core d Param.S) := by
      by_cases hc : Fork.crease = false
      · exact (EScene.ev hc).mono fun h _ => h
      · exact Eventually.of_forall fun _ hf => (hc hf).elim
    filter_upwards [EReport.ev, ESeal.ev, hscene, TransmissionChannel.later, hS]
      with idx hr he hc ht high
    let := era
    let := ELog.base
    let := ELog.issue
    let := ELog.gauge
    let := ELog.core
    let := ELog.pin
    have := hr.prepared.base
    have := hr.prepared.eBase
    have hd := damping he ht.base.duet high
    cases eq : Fork.crease with
    | false =>
      obtain ⟨d, h⟩ := hc eq
      exact closedGeometry h hd
    | true =>
      have := hr.stopCore eq
      rw [eq] at he
      exact creaseGeometry he hd

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.prove_gate

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
