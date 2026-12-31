module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB.Skirmish
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ReactorCircuit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Interior consequences

Here we specialize the slab estimate to rule out a constraint generated
by a linearized solution controlled only on the grid. We also show
a retarded solution to a particular forced equation is pure gauge on
any suitable past set.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

namespace PB
open SmoothBranching.Extensions

/-! ## Constraint on the grid -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℝ} {n : ℕ}

theorem jnorm_j1 {u : Ground E} {z : V 4}
    (hu : ContDiffAt ℝ ((n : ℕ∞ω) + 1) u.uncurry z) :
    jnorm n u.j1.uncurry z ≤ jnorm (n+1) u.uncurry z := by
  rw [uncurry_j1, jnorm_prod (WJ.j1_cd hu le_rfl)]
  exact max_le (jnorm_mono (by omega))
    ((jnorm_pi_le_iff (WJ.j1_cd hu le_rfl).snd (jnorm_nonneg ..)).mpr fun i => jnorm_pd hu i)

theorem grid_bound {w : Ground E}
    (hc : ∀ z ∈ tube ki, ContDiffAt ℝ n w.uncurry z)
    (hp : Function.Periodic w P) :
    ∃ B : ℝ, ∀ m : ℤ, ∀ x ∈ ki, jnorm n w.uncurry (tx (m * P) x) ≤ B := by
  have hh : ContinuousOn (fun x => jnorm n w.uncurry (tx 0 x)) ki :=
    fun x hx => (((hc (tx 0 x) (by simpa [tube])).continuousAt_jnorm).comp
      (continuousAt_const.tx continuousAt_id)).continuousWithinAt
  obtain ⟨B,hb⟩ := isCompact_ki.bddAbove_image hh
  refine ⟨B, fun m x hx => ?_⟩
  have hp' : Function.Periodic w (m * P) := by simpa using hp.zsmul m
  have e : (fun z => w.uncurry (z + tx (m*P) 0)) = w.uncurry := by ext; simp [uncurry, sp_add, hp' _]
  rw [show tx ((m : ℝ)*P) x = tx 0 x + tx (m*P) 0 by simp [← tx_add], ← Raid.jnorm_add_right, e]
  exact hb ⟨_,hx,rfl⟩

variable {u v : Ground G} {s : Scene} {ch : Cyl.Ch}

theorem grid_first {i : Setup} (hp : i.Periodic P) (m : ℤ) :
    ∃ j, (m : ℝ)*P ∈ first i.span j := by
  refine ⟨m * i.reps P, ?_⟩
  unfold first
  push_cast
  rw [mul_assoc, hp.reps]
  exact left_mem_Icc.mpr (le_add_of_nonneg_right (half_pos hp.span_pos).le)

set_option synthInstance.maxSize 2048 in
/-- The constraint variation is local near grid points. -/
theorem Palace.grid_rate (h : Palace s ch u ki)
    (hp : s.Periodic P) (hu : Function.Periodic u P)
    (hv : ∀ z ∈ tube ki, ContDiffAt ℝ 200 v.uncurry z)
    (hg : GridRate P 200 v) :
    GridRate P 100 (s.dC u v) := by
  let F := fun t x => fderiv ℝ Reduced.C (s.auxState u t x)
  have hc z (hz : z ∈ tube ki) : ContDiffAt ℝ 100 (uncurry F) z :=
    have hf : ContDiffAt ℝ 101 Reduced.C ((s.auxState u).uncurry z) :=
      Reduced.C_cd contDiffAt_id (h.good _ hz)
    (hf.fderiv_right (by decide)).comp z
      (auxState_cd (l := 100) (h.shape.of_le (by decide))
        (h.cloak.cd.contDiffAt.of_le (by decide)))
  obtain ⟨D,hD⟩ := grid_bound (n := 100) hc (P := P) (fun t => funext fun x =>
    congrArg (fderiv ℝ Reduced.C) (Prod.ext (congrFun (hp.env orthodox hu t) x)
      (congrFun (periodic_j1 hu t) x)))
  obtain ⟨B,hB⟩ := hg
  refine ⟨2^100 * D * B, fun m hm x hx => ?_⟩
  let z := tx (m * P) x
  have hz : z ∈ tube ki := by simpa [tube, z]
  obtain ⟨_,ht⟩ := grid_first hp.setup m
  have e : (s.dC u v).uncurry =ᶠ[𝓝 z] fun y => uncurry F y (0,v.j1.uncurry y) := by
    filter_upwards [((continuous_apply 0).continuousAt (x := z)).eventually
      (h.shape.denvξ_off orthodox u v 0 ht)] with y hy
    exact congrArg (fun d => uncurry F y (d,_)) (congrFun hy (sp y))
  have hj := (hv z hz).of_le (show (↑(100:ℕ):ℕ∞ω)+1 ≤ _ by norm_num)
  rw [jnorm_congr e, mul_assoc _ B]
  refine (jnorm_clm_apply (k := 100) (hc z hz)
    (contDiffAt_const.prodMk (j1_cd_pb hj))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hD m x hx) (by positivity)) ?_
      (jnorm_nonneg ..) (mul_nonneg (by positivity) ((jnorm_nonneg ..).trans (hD m x hx))))
  rw [jnorm_prodMk contDiffAt_const (j1_cd_pb hj),
    show jnorm 100 (fun _ => (0 : Reduced.Param)) z = 0 from jnorm_zero_fun, max_eq_right (jnorm_nonneg ..)]
  exact ((jnorm_j1 hj).trans (jnorm_mono (by decide))).trans (hB m hm x hx)

/-! ## Retarded comparison for metric variations -/

theorem jet_of_match {w y : Ground E} {H : Set (V 4)} {z : V 4}
    (hw : ContDiffAt ℝ 1 w.uncurry z) (hy : ContDiffAt ℝ 1 y.uncurry z)
    (hz : z ∈ H) (hu : UniqueDiffWithinAt ℝ H z)
    (he : w.uncurry =ᶠ[𝓝[H] z] y.uncurry) :
    w.j1.uncurry z = y.j1.uncurry z := by
  have hd := he.fderivWithin_eq (𝕜 := ℝ) (he.eq_of_nhdsWithin hz)
  rw [(hw.differentiableAt (by decide)).fderivWithin hu, (hy.differentiableAt (by decide)).fderivWithin hu] at hd
  rw [uncurry_j1, uncurry_j1]
  exact Prod.ext (he.eq_of_nhdsWithin hz)
    (funext fun _ => by unfold WJ.j1 grad pd; rw [hd])

namespace Palace

variable (h : Palace s ch u ki)
include h

theorem lc_cd {z} (hz : z ∈ tube ki) :
    ContDiffAt ℝ 1 (orthodox.lc s u).uncurry z :=
  have hs : ContDiffAt ℝ 1 (orthodox.state s u).uncurry z :=
    ((h.shape.of_le (by decide)).env (k := 1) orthodox u).cd.contDiffAt.prodMk
      (show ContDiffAt ℝ 1 u.j2.uncurry z by rw [uncurry_j2]; exact WJ.j2_cd (h.cd _) le_rfl)
  have hg : ContDiffAt ℝ ∞ Reduced.form.lin ((orthodox.state s u).uncurry z) :=
    WJ.Form.smoothAt.lin (Reduced.form_smoothAt (h.good _ hz))
  (hg.of_le (by decide)).comp z hs

theorem retarded [PDE.FinitePropagation] {H : Set (V 4)}
    (hc : IsClosed H) (hs : H ⊆ tube ki)
    (hp : ∀ z ∈ H, PDE.PastStep (met u) H z) (hr : s.sensors ⊆ H)
    {w : Ground G}
    (hv : ∀ z ∈ H, ContDiffAt ℝ 2 v.uncurry z)
    (hw : ∀ z ∈ H, ContDiffAt ℝ 2 w.uncurry z)
    (he : EqOn (s.dF u v).uncurry (s.dF u w).uncurry H)
    (hi : ∃ T, ∀ z ∈ H, z 0 ≤ T → v.uncurry z = w.uncurry z) :
    EqOn v.uncurry w.uncurry H := by
  obtain ⟨T,hi⟩ := hi
  obtain ⟨_,hq,ht⟩ := h.shape.timed
  have hg z hz := h.good z (hs hz)
  have dom : Raid.Domain (orthodox.lc s u) (orthodox.delay s u) H :=
    ⟨hc, hs, fun _ hz => psym_past rfl (hg _ hz) (hp _ hz),
      fun j => (Duty.delay_sensor_subset _ _ j).trans hr⟩
  obtain ⟨m,hm⟩ := exists_int_lt (T/s.setup.span)
  have ha := (lt_div_iff₀ h.shape.span_pos).mp hm
  intro z hz
  rcases le_total (z 0) T with he'|he'
  · exact hi _ hz he'
  suffices v.j1.uncurry z = w.j1.uncurry z from congrArg Prod.fst this
  refine dom.compare (fun _ g => h.lc_cd (hs g))
    (fun _ g => Reduced.form_good (hg _ g))
    (fun _ => ⟨h.shape.span_pos,_,hq,Duty.delay_timed _ ht h.shape.span_pos hq⟩)
    (a := m*s.setup.span) (fun _ => ⟨m,rfl⟩)
    (fun _ g => hv _ g.1) (fun _ g => hw _ g.1) ?_ ?_ ⟨hz,ha.le.trans he',le_rfl⟩
  · intro y hy
    have e v : (s.dF u v).uncurry y =
        ((orthodox.delay s u).plus (orthodox.lc s u) v).uncurry y :=
      Doctrine.deval_split _ (Reduced.form_smoothAt (hg _ hy.1))
    rw [← e, ← e]
    exact he hy.1
  · intro y hy hy'
    have hd := Reactor.step_uniqueDiff ((Reduced.sliced_decode _).mpr (hg _ hy)) hy (hp _ hy)
    refine jet_of_match ((hv _ hy).of_le (by decide)) ((hw _ hy).of_le (by decide)) hy hd ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_apply 0).continuousAt.eventually (ge_mem_nhds (hy'.trans_lt ha)))]
    exact fun y g g' => hi y g g'

end Palace

/-! ## Producing pure gauges -/

theorem Cloak.future_past {w : Ground E} (h : Profile n w)
    (hz : ∃ T, ∀ t, T ≤ |t| → w t = 0) :
    Cloak n w := by
  obtain ⟨T,hz⟩ := hz
  obtain ⟨D,hD⟩ := (((isCompact_Icc : IsCompact (Icc (-T) T)).prod isCompact_cube).image
    (txCLE 3).continuous).bddAbove_image h.cd.continuous_jnorm.continuousOn
  refine Cloak.of_bound h.cd (fun _ _ => h.per _) (le_max_left 0 D) (fun z => ?_)
  rcases le_or_gt |z 0| T with ht|ht
  · obtain ⟨m,hm⟩ := cube_shift (sp z)
    have e : (fun y => w.uncurry (y + tx 0 (grid m))) = w.uncurry := by
      ext; simp [uncurry, sp_add, h.per _ _ _]
    rw [← e, Raid.jnorm_add_right]
    refine le_trans (hD ⟨_, ?_, rfl⟩) (le_max_right ..)
    exact ⟨(z 0, sp z + grid m), ⟨abs_le.mp ht,hm⟩, by
      change tx (z 0) _ = _
      rw [show tx (z 0) _ = tx (z 0) (sp z) + tx 0 (grid m) by rw [← tx_add, add_zero], tx_sp]⟩
  · have e : w.uncurry =ᶠ[𝓝 z] 0 :=
      ((continuous_apply 0).abs.continuousAt.eventually (le_mem_nhds ht)).mono fun y g =>
        congrFun (hz _ g) (sp y)
    rw [jnorm_congr e, jnorm_zero_fun]
    exact le_max_left ..

variable {a w : Ground X} {γ : ℕ}

namespace Palace
open scoped SmoothBranching.Ultra.UPar

variable (h : Palace s ch u ki)
include h

theorem produce [ClipAPI] {θ : Turf} {k : ℕ∞}
    (hr : Ready γ ki u)
    (hl : s.Lease θ u ki ∅ k) (hk : 1000000 ≤ k) (hθ : θ.Valid)
    (ha : Profile 500 a) (hz : ∃ T, ∀ t, T ≤ |t| → a t = 0) :
    ∃ w : Ground X, Profile 4 w ∧ (∃ T, ∀ t ≤ T, w t = 0) ∧
      EqOn (NX u (s.aux .x u w)).uncurry a.uncurry (tube ki) := by
  let f := fun t x => unscale γ .x (u t x) (a t x)
  have hc := (unscale_cd γ .x).of_le (show (↑(500:ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hf : Cloak 500 f :=
    (h.cloak.prod (.future_past ha hz)).comp ((hc.comp contDiff_fst).clm_apply contDiff_snd)
  obtain ⟨w,hw,-,-,he,hw'⟩ := hl.solve .x 500 le_rfl (le_trans (by decide) hk)
    (by upar at hθ.tower) f hf.profile hf.iso (fun _ _ hx => hx.elim)
  obtain ⟨T,hT⟩ := hz
  refine ⟨w, hw.of_le (by decide), hw' ⟨-T,fun t ht => ?_⟩, fun z hz => ?_⟩
  · funext x
    simp [f, hT t ((show T ≤ -t by linarith only [ht]).trans (neg_le_abs t))]
  · change _ *ᵥ s.aux _ u w _ _ = _
    rw [he _ _ hz]
    dsimp only [f, unscale]
    rw [(ClipAPI.clips γ).eq _ (hr _ _ hz)]
    exact Aux.x.N_invN (h.good _ hz) a

theorem drape_field (hw : Profile 4 w) :
    ∀ z ∈ tube ki, ContDiffAt ℝ 2 (Ground.curry (drape ch u w)).uncurry z := by
  rw [uncurry_curry]
  exact fun _ hz => drape_cd ch (h.cd _) (hw.cd.contDiffAt.of_le (by decide)) (h.good _ hz)

theorem drape_past (hw : Profile 4 w) (hz : ∃ T, ∀ t ≤ T, w t = 0) :
    ∃ T, ∀ z, z 0 ≤ T → (Ground.curry (drape ch u w)).uncurry z = 0 := by
  obtain ⟨T,hT⟩ := hz
  rw [uncurry_curry]
  refine ⟨T-1, fun z hz => ?_⟩
  have hc := (h.cd z).of_le (show 1 ≤ _ by decide)
  have op : IsOpen {y : V 4 | y 0 < T} := isOpen_lt (continuous_apply _) continuous_const
  rw [drape_congr ch (subset_closure (op.interior_eq.symm ▸ (show z 0 < T by linarith)))
    hc hc (fun _ _ => rfl) (hw.cd.contDiffAt.of_le (by decide))
    (b := 0) contDiffAt_const (fun y hy => congrFun (hT _ (le_of_lt hy)) (sp y)), drape_zero]

theorem produce_eq [WardAPI] [GeometryAPI] (hn : s.setup.na = 0)
    (hc : Vanish ki (s.C u))
    (ha : Profile 500 a)
    (hw : Profile 4 w)
    (he : EqOn (NX u (s.aux .x u w)).uncurry a.uncurry (tube ki)) :
    EqOn (NE u (s.dF u (Ground.curry (drape ch u w)))).uncurry
      (s.B u a).uncurry (tube ki) := by
  let v := Ground.curry (drape ch u w)
  have eq : EqOn (s.dC u v).uncurry a.uncurry (tube ki) :=
    fun _ hz => ((h.desk hz).aux_x' (hw.cd.contDiffAt.of_le (by decide)) (h.jet hc hz)
      (fun _ g => h.desk (h.sensors _ g))).symm.trans (he hz)
  intro z hz
  have hv := h.drape_field hw z hz
  have dw : dWeft ch u v z = 0 :=
    drape_vacuum (h.dense hz) (h.cloak.cd.contDiffAt.of_le (by decide)) hw.cd.contDiffAt
      hv (h.good _ hz) (h.bundle.clear hc) (fun y _ => congrFun (uncurry_curry _) y)
  refine ((h.desk hz).dward hv 0 (h.jet hc hz) (h.eq _ _ hz)
    (fun _ g => hc _ _ (h.sensors _ g))).trans ?_
  rw [dw, zero_add, Scene.alloc_eq_zero hn]
  refine (sub_zero _).trans (Scene.B_congr ?_ (fun _ g _ => eq (h.sensors _ g)))
  change (s.dC u v).j1.uncurry z = a.j1.uncurry z
  rw [uncurry_j1, uncurry_j1]
  exact j1_closure (dC_cd (l := 1) (h.shape.of_le (by decide))
    ((h.cd z).of_le (by decide)) (h.good _ hz) hv)
    (ha.cd.contDiffAt.of_le (by decide)) (h.dense hz) eq

end Palace

end PB

open PB

variable [ClipAPI] [PanelAPI] [LabelAPI] [WardAPI] [BarrierAPI] [LeaseAPI]
  [GeometryAPI] [RegAPI] [RunAPI] [StabilityAPI] [Gear.TurnAPI] [ThermostatAPI]
  [Gear.ThermalLaw] [GridAPI] [BenchLAS] [PDE.FinitePropagation] [StateAPI] [He.RenewalAPI]

theorem siegeAPI : SiegeAPI where
  kick hi hk ha hθ :=
    let ⟨_,hd,_,hc,_,hb,h,h'⟩ := PB.kick hi hk ha hθ
    ⟨_,hd,_,hc,_,hb,h, fun _ _ he hv hs hd hd' => h' _ _ ⟨he,hv,hs,hd,hd'⟩⟩
  blackout hi hk ha hθ := PB.blackout hi hk ha hθ
  «seal» {θ i u k P} hi hk ha hθ hf v hv he hg := by
    have h := (keepI hi hk ha.stable hf).toPalace
    have b := h.dbundle (hi.clear hk ha.stable hf).1 (v := v)
      (fun _ hz => (hv _ hz).of_le (by decide)) (dξ := 0) he
      (Scene.alloc_eq_zero hi.setup.no_alloc _)
    have hz := PB.blackout hi hk ha hθ (isCompact_ki.isClosed.preimage continuous_sp) Subset.rfl
      (ring_past h.good h.cloak.per hi.out ⟨by norm_num, le_rfl⟩) (fun _ g => h.sensors _ g)
      .c _ b.cd (fun _ g => b.eq _ _ g)
      (fun m _ x hx =>
        have g : tx (m * P) x ∈ tube ki := by simpa [tube]
        dC_cd (l := 100) (h.shape.of_le (by decide)) (h.cloak.cd.contDiffAt.of_le (by decide))
          (h.good _ g) ((hv _ g).of_le (by decide)))
      (h.grid_rate (stationI hi).period hi.periodic hv hg)
    have hz' : Vanish ki (i.shrink.dC u v) := by
      intro t x hx
      have e := hz (tx t x) (by simpa)
      rw [uncurry_tx] at e
      exact congrArg Prod.fst e
    exact ⟨hz',fun _ g => b.clear hz' g⟩
  pure hi hk ha hθ hf _ hc hs hp hr a hcd hz v hv hw he := by
    have h := (keepI hi hk ha.stable hf).toPalace
    obtain ⟨_,hr'⟩ := readyI hi
    have hd := hcd.of_le (show 500 ≤ _ by decide)
    obtain ⟨y,hy,hy',he'⟩ := h.produce hr' (hi.leaseI hk ha hθ) hk hθ hd hz
    have f := h.produce_eq hi.setup.no_alloc (hi.clear hk ha.stable hf).1 hd hy he'
    refine ⟨y,hy.of_le (by decide),hy',
      (h.retarded hc hs hp (by rwa [Setup.shrink_sensors])
        (fun _ g => (hv _ g).of_le (by decide))
        (fun _ g => h.drape_field hy _ (hs g))
        (fun _ g => (NE_eq (h.good _ (hs g))).mp ((he g).trans (f (hs g)).symm)) ?_).trans ?_⟩
    · obtain ⟨t,ht⟩ := hw
      obtain ⟨t',ht'⟩ := h.drape_past hy hy'
      exact ⟨min t t',fun _ g l => (ht _ g (le_min_iff.mp l).1).trans
        (ht' _ (le_min_iff.mp l).2).symm⟩
    · rw [uncurry_curry]
      exact fun _ g => ((h.desk (hs g)).J_eq y).symm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.siegeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
