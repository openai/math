module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSurface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Overlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleClassic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Assembling expanding station estimates

* An expanding edge is unchanged by canonical extension to the torus.
* Tangent geometry then yields the scene used at the merger.
* The frequency window there is ample: the sink exponent is
  even smaller than the uniform damping threshold.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
noncomputable section
open scoped Ultra.UPar

section

open Cyl World Geometry Set
open scoped Topology Matrix.Norms.Elementwise

/-! ## With a floor of regularity and base geometry -/

section Overlay

variable {h : Sheet} {e : Bichar.Met} {P : ℝ}

lemma ann {x : V 4} (hx : x ∈ shell 0.114 stop) :
    rad (sp x) ∈ Icc 0.114 0.202 :=
  ⟨hx.1, hx.2.trans (by norm_num [stop])⟩

lemma onto [EdgeFacts] (he : h.Edge e 0.114 stop)
    (hp : 0 < P) (hper : Bichar.shift P e = e)
    (hb : h.InShell 0.136 0.183) : OnOverlay h e P := by
  have hs : h.SameGerm e (extendE e) := by
    refine ⟨he.toValid, fun s x => ?_⟩
    have : h.pt s x ∈ shell 0.114 stop := by
      rw [shell, mem_ofPred, Sheet.pt, sp_tx, he.rad_phase]
      exact Ioo_subset_Icc_self (he.bounds s x)
    exact (extendE_germ (ann this)).mono fun _ hy => (hy e).symm
  have hn : h.Edge (extendE e) 0.114 stop := by
    refine ⟨hs.valid, he.toInShell, fun y hy => ?_⟩
    obtain ⟨T, hT⟩ := he.finite y hy
    refine ⟨T, fun x hx => hT x <| hx.change fun z hz v => ?_⟩
    change (Cone.ofSlice (extendE e z)).causal v → (Cone.ofSlice (e z)).causal v
    rw [extendE_eq _ (ann hz)]
    exact id
  have per : Bichar.shift P (extendE e) = extendE e :=
    funext <| periodic_extendE fun z _ => congrFun hper z
  exact ⟨hn, hb.bounds, hn.periodic hp per, hs.m, hs.strict,
    fun H => ⟨hs.ns H.toNS, by rw [hs.m, hs.a]; exact H.decay⟩⟩

lemma assembleOverlay [EdgeFacts] {g : Fabric} {G M : ℕ}
    (hG : 24 ≤ G) (hm : G + 5 ≤ M) (hb : Base g) (hc : IsCd M g)
    (hp : 0 < P) (hper : Bichar.shift P (ge g) = ge g) :
    Overlay (ge g) P G M := by
  have hco : ContDiffOn ℝ M g X := fun _ hx => (hc.contDiffAt hx).contDiffWithinAt
  have hc₂ : ContDiffOn ℝ 2 g X := hco.of_le (by exact_mod_cast show 2 ≤ M from by omega)
  have hcg : ContDiff ℝ M (ge g) := contDiff_back (WithTop.coe_le_coe.mpr le_top) hco .e
  have hl : rim ∈ Icc 0.112 0.14 := ⟨by norm_num [rim], by norm_num [rim]⟩
  have hr : stop ∈ Icc 0.182 0.203 := ⟨by norm_num [stop], by norm_num [stop]⟩
  refine ⟨⟨hp, hper, by norm_num [rim], hb.setup_e hc₂ hl hr, hG, fun _ _ =>
    hcg.contDiffAt.of_le (by exact_mod_cast hm)⟩,
    contDiff_extendE (WithTop.coe_le_coe.mpr le_top) fun _ _ => hcg.contDiffAt,
    sliced_extendE fun x hx => hb.sliced_e (le_trans (by norm_num) hx.1.le),
    fun {h} he => ?_⟩
  have hp' : (0 : ℝ) < 0.114 := by norm_num
  have hm' : (0.114 : ℝ) ∈ Icc 0.112 0.14 := ⟨by norm_num, by norm_num⟩
  have hs := hb.setup_e hc₂ hm' hr
  have shoulder (a b : ℝ) (ha : a ≤ 0.14) (hb' : 0.182 ≤ b)
      (r : ℝ) (hr' : r ∈ Icc 0.114 a ∪ Icc b stop) : Radial (ge g) r :=
    hr'.elim (fun h => hb.radial_e ⟨hm'.1.trans h.1, h.2.trans ha⟩)
      (fun h => hb.radial_rear ⟨hb'.trans h.1, h.2.trans hr.2⟩)
  have he' := he.enlarge hs hp' hp hper (by norm_num [rim]) le_rfl
    (shoulder _ _ hl.2 hr.1)
  exact onto he' hp hper <| he'.inShell_shrink he'.toInShell hs hp' hp hper (by norm_num)
    (by norm_num) (by norm_num [stop]) (shoulder _ _ (by norm_num) (by norm_num))

public theorem overlayAPI [EdgeFacts] : OverlayAPI where
  overlay h hz :=
    assembleOverlay (by upar at hz.valid.tower) (by upar at hz.valid.tower)
      h.base h.cd h.period_pos h.period

end Overlay

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.overlayAPI

section
open scoped RealArith

open Cyl World Geometry Set
open scoped Matrix.Norms.Elementwise

/-! ## Slow exponent at a sink -/

lemma exponent_lt [Sheet.RayAPI] {h : Sheet} {g : Bichar.Met} {a b ν P : ℝ}
    {q : ℝ → V 3} (hv : h.Valid g) (hp : h.Periodic g P)
    (hq : h.Orbit g q) (hqp : Function.Periodic q P) (hs : h.InShell a b)
    (hd : Damping.Freq ν g {x | rad x ∈ Icc a b}) :
    -Real.log (h.m g 0 (q 0) P) / P < ν := by
  obtain ⟨c, hc, C, hf⟩ := hd
  apply lt_of_le_of_lt _ hc.2
  rw [div_le_iff₀ hp.pos]
  by_contra! hfails
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (-Real.log (h.m g 0 (q 0) P) - c * P))
  rw [div_lt_iff₀ (sub_pos.mpr hfails)] at hn
  have hbound : -Real.log (h.m g 0 (q 0) (n • P)) ≤ C + c * |n • P - 0| :=
    le_trans (neg_le_abs _) (hf (hv.on_sheet hs 0 (q 0) (n • P)))
  have hpow := hv.raw.orbit_m_zsmul hp hq hqp 0 (n : ℤ)
  rw [natCast_zsmul, zero_add, zpow_natCast] at hpow
  rw [hpow, Real.log_pow, sub_zero, abs_of_nonneg (nsmul_nonneg hp.pos.le n),
    nsmul_eq_mul] at hbound
  rarith [hbound, hn]

/-! ## Station records on an extended metric -/

section

open BaseStation (P e)
open ECore (Γ)

variable [Sheet.BridgeAPI] [Obs.EGain.StrideAPI]
variable [Target] [BaseStation] [ECore]

lemma record {S G : ℕ} {h : Sheet} {src sink : ℝ → V 3} {K : Set (V 3)}
    (hS : 1 ≤ S) (hG : Target.r + 40100 + 10 ≤ G)
    (hcd : ContDiff ℝ G e) (hs : ∀ x, Sliced (e x))
    (he : h.Edge e 0.114 stop) (hr : h.Reg G)
    (hb : ∀ s x, h.r s x ∈ Ioo rim stop)
    (hp : h.Periodic e P)
    (hn : h.North e G src sink)
    (hsrc : Function.Periodic src P)
    (hsink : Function.Periodic sink P)
    (ht : Pin.Tangency e P K (h.phase 0 (src 0)))
    (hΓ : Γ = h.extGraph)
    (hpath : ∀ t, ECore.src t = (Bichar.pRay e 0 (h.phase 0 (src 0)) t).1)
    (hχ : -Real.log (h.m e 0 (sink 0) P) / P < 0.001 / S) :
    ∃ _ : SceneData, SceneStamp S := by
  let : SceneData := ⟨src 0, sink 0, -Real.log (h.m e 0 (sink 0) P) / P, 0.114⟩
  have key (k : ℕ) (hk : 1 ≤ k) (hle : k + 10 ≤ G) :
      SceneData.s.Local k ∧ SceneData.s.pin = src := by
    have hf : h.Front e := ⟨he.toValid, he.face⟩
    obtain ⟨hl, heq, _⟩ := hf.scene_local hp hk
      (fun s _ hx => (hr s hx).of_le (by exact_mod_cast hle))
      (hcd.of_le (by exact_mod_cast hle)) hs hb
      ⟨hn.toNS, hsrc, hsink, fun i hi => hn.decay i (by omega)⟩ ht
    rw [SceneData.s, hΓ]
    exact ⟨hl, heq⟩
  obtain ⟨hl, hpin⟩ := key (Target.r + 10000) (by omega) (by omega)
  have eq : SceneData.s.Γ = h.extGraph := hΓ
  refine ⟨inferInstance, ⟨⟨⟨hl, ?_, ?_⟩, ?_⟩, ⟨hχ.trans_le ?_⟩, ?_, (key _ (by omega) hG).1, hχ⟩⟩
  · exact show (0.114 : ℝ) ∈ Ioo 0 rim from ⟨by norm_num, by norm_num [rim]⟩
  · rw [eq, Sheet.ext_gap]
    exact fun p _ => he.finite p
  · intro t
    have hr := hn.sourcePole.orbit
    rw [hpath, he.invariant, hr.step, Graph.Scene.pinPt, hpin, eq,
      Sheet.ext_pt (hr.rad t), Sheet.pt, sp_tx]
  · exact (div_le_self (by norm_num) (by exact_mod_cast hS)).trans (by norm_num)
  · refine Obs.EGain.StrideAPI.good_base h sink he.toValid hp ?_ (fun _ _ => he.face ..)
      hn.sinkPole.orbit hsink rfl (hn.sourcePole.orbit.rad _) rfl ?_ ?_ hn.sinkPole.decays
    · rw [hΓ]; exact fun _ _ hx => Sheet.ext_radius hx
    · simpa only [pow_zero, mul_one] using hn.decay 0 (by omega)
    · simpa only [pow_one] using hn.decay 1 (by omega)

end

/-! ## Header specializing to an aligned record -/

open BaseStation (P e)

public lemma sceneStamp [SiteCore] [HeaderWorld] [Sheet.RayAPI] [EdgeFacts]
    [Sheet.BridgeAPI] [Obs.EGain.StrideAPI]
    [Target] [bs : BaseStation] [ECore]
    {φ : Farm} {r : ℝ} {s : Shell} {ep : Bichar.Phase}
    (hh : Header φ r s)
    (hc : φ.crease = false)
    (hG : Target.r + 40100 + 10 ≤ φ.θ.G)
    (hbs : bs = station s.p s.g)
    (hp : Pin.Tangency s.e P φ.K ep)
    (ht : Pin.Tangency e P φ.K ep)
    (hpath : ∀ t, ECore.src t = (Bichar.pRay e 0 ep t).1)
    (hΓ : ECore.Γ = (edge s.e rim stop).extGraph) :
    ∃ _ : SceneData, SceneStamp φ.θ.S := by
  subst bs
  let h := edge s.e rim stop
  let : BaseStation := station s.p s.g
  have hg : φ.θ.G + 5 ≤ φ.j := by upar at hh.farm.turf.tower
  have per := hh.edgeSetup.period
  have overlay : Overlay s.e s.P φ.θ.G φ.j :=
    assembleOverlay (by omega) hg hh.base hh.isCd hh.P_pos per
  have H := hh.healthy.north ep hp.toUp hc
  have he : h.Edge s.e rim stop := H.toEdge
  obtain ⟨src, sink, hn, rfl⟩ := H.north
  have ho := overlay.onEdge he
  have pp := he.periodic hh.P_pos per
  obtain ⟨hsrc, hsink⟩ := hn.periodic he.toValid pp abs_one
  have g : φ.θ.G ≤ φ.j := by omega
  refine record (by upar at hh.farm.turf.tower) hG (overlay.cd.of_le (by exact_mod_cast g))
    overlay.sliced ho.edge H.high he.bounds ho.periodic (ho.north hn)
    hsrc hsink ht hΓ hpath ?_
  have hm : h.m e = h.m s.e := ho.mult
  rw [hm]
  refine exponent_lt he.toValid pp hn.sinkPole.orbit hsink
    ⟨fun t x => ?_, he.face⟩ hh.freq_e
  have hr : stop ≤ r := le_trans (by norm_num [stop]) hh.r_lo
  exact Ioo_subset_Ioo (by norm_num [rim]) hr (he.bounds t x)

end

section

open Ultra Param Stab Geometry

public theorem makeScene
    [SiteCore] [HeaderWorld] [Sheet.RayAPI] [EdgeFacts]
    [Sheet.BridgeAPI] [Obs.EGain.StrideAPI]
    [Fork] [Device] [Program] [Bench] [Stock] [Scope] [Venue]
    [CPU.Annual] [CoreSeed] [ELog] [Target] [Channel] [SiteData]
    [SurfaceChannel] [CoreSeedOK] [ESeal] : EScene where
  ev hc := by
    have hg : Ev (Target.r + 40100 + 10 ≤ graphG) :=
      ((Std.const (Target.r + 40100 + 10)).lt_giant (show 0 < 15 by decide)).mono le_of_lt
    filter_upwards [SurfaceChannel.later, CoreSeedOK.crease, ESeal.ev, hg] with i h he k g
    let : BaseStation := ELog.base
    let : ECore := ELog.core
    let : Merger.PinChoice := ELog.pin
    let : Issue := ELog.issue
    let : BiGauge := ELog.gauge
    obtain ⟨ep, hp, ht, -, hpath⟩ := k.pin
    exact sceneStamp h.center.header (he.trans hc) g k.base hp ht hpath (k.graph hc)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.makeScene

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
