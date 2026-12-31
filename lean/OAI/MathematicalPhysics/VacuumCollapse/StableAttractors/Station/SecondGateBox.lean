module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondConicTry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondLineupAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondMountAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSiteBeam -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI

-- internal

/-!
# Linear gate shots at installation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

open scoped Accelerate FastAdditive
set_option autoImplicit false

noncomputable section

open Set Filter Topology Focus Cyl ER

namespace GateBox
variable {c : Source.Config}

/-- A testable beam encoding a prescribed phase direction at x. -/
@[expose] public def Shot (s : Station c) (b : Set (X 3)) (x q : X 4) : Prop :=
  ∃ (j : Job c) (i : j.Id), j.root = s ∧ j.box = b ∧ j.Testable ∧
    j.base.psi x ∈ interior j.arena ∩ (j.beam i).punct j.G 0 ∧
    ∃ a : ℝ, 0 < a ∧ grad4 ((j.beam i).phase ∘ j.base.psi) x = a • q

/-- Shots filling the null cone near a nonzero frequency. -/
@[expose] public def Gate (s : Station c) (b : Set (X 3)) (x : X 4) : Prop :=
  ∃ ξ : X 4, ξ ≠ 0 ∧ (s.G .inner x).inv.bil ξ ξ = 0 ∧
    ∀ᶠ q in 𝓝 ξ, (s.G .inner x).inv.bil q q = 0 → Shot s b x q

-- begin internal

open Kernel Ray Veil

variable [c.Ready] {s : Station c} {b : Set (X 3)}
    {p : Port} {x q : Pt}

variable {F : Wedge.Forge} (hs : s.Good) (home : s.Home F b) (cover : tsupport s.profile ⊆ b)
include hs home cover

def Ready (s : Station c) (b : Set (X 3)) (p : Port) : Prop :=
  s.Lineup (fun _ : Fin 1 => p) ∧ s.record p ∈ interior b

lemma shoot_ready (hr : Ready s b p) (hx : x 0 < p.time)
    (he : p.hit s.glass (x 0) = s.orbit.psi x)
    (hq : ∃ a : ℝ, 0 < a ∧ (jac s.orbit.psi x).tp.mv (p.q s.glass (x 0)) = a • q) :
    Shot s b x q := by
  -- Mount the singleton.
  obtain ⟨j, i, v, hs', hb, hp, ht, hv⟩ :
      ∃ (j : Job c) (i : j.Id) (v : j.Venue),
        j.root = s ∧ j.box = b ∧ j.nominal i = p ∧ j.Testable ∧ v.Prepared := by
    have hu : F.upper ∈ Ico F.upper (2 * F.upper) :=
      ⟨le_rfl, by linarith only [home.engine.upper]⟩
    obtain ⟨δ, hδ, hd⟩ := ((hr.1.mount hs home (fun _ => hr.2) hu one_pos).and
      (Ioo_mem_nhdsGT home.engine.top)).exists
    obtain ⟨T, a, ha, h⟩ := hδ.exists
    obtain ⟨w, hw⟩ := h.exists
    have hv := (hw 1).1
    exact ⟨a.job s _ b w 1, (0 : Fin 1), _, rfl, rfl, ha.nominal 0,
      ⟨rfl, rfl, ⟨_, hv.toSound⟩, home.deck hs hu hd, cover⟩, hv⟩

  -- Decode along ray.
  subst s b p
  have hm := hv.center_mem i
  have he' := (j.port_hit i hm.1 (x 0)).symm.trans he
  have hn : x 0 ≠ (j.beam i).o 0 := hx.ne
  have sight := hv.lineup.sight i
  have pil := hs.aim_pilot sight.inside (ne_zero_of_mem_shell sight.unit)
  have tr : x 0 ≤ j.root.reach (j.nominal i) := hx.le.trans (pil.time_gt hs).le
  have th := tr.trans (hv.reach_hi ht.deck i).le
  obtain ⟨a, ha, eq⟩ := hq
  refine ⟨j, i, rfl, rfl, ht, ⟨?_, ?_⟩, a, ha, ?_⟩
  · exact he ▸ hv.nominal_mem ht.deck tr
  · exact he' ▸ Beam.fire_punct ⟨hm.1, by simp⟩ th hn
  have hp := Beam.fire_punct (G := j.G) hm th hn
  have hb := hv.beam i
  have grad : grad4 (j.beam i).phase (j.root.orbit.psi x) = (j.nominal i).q j.root.glass (x 0) := by
    rw [← he']
    unfold grad4
    rw [Beam.Good.grad_phase ((hb.dec_reg hp).diff le_top)]
    exact (hb.decodes _ hm _ th hn).jac.trans (j.port_q i hm.1 (x 0)).symm
  change grad4 (_ ∘ j.root.orbit.psi) _ = _
  rw [← eq, ← grad]
  exact pull_cov_grad ((ht.deck.psi x (mem_univ _)).diff le_top)
    (he' ▸ (hb.phase_reg hp).diff le_top)

def backPort (s : Station c) (t : ℝ) (z : Phase 3) : Port :=
  (event t z, Sky.label (s.glass (event t z)) z.2)

variable {z : Phase 3}

/-- If a ready vertex can be placed on the ray ahead of the site. -/
lemma shoot_flow {t} (ht : x 0 < t) (hf : Flows s.glass 0 (x 0) t z)
    (hr : Ready s b (backPort s t (flow s.glass 0 (x 0) t z)))
    (he : event (x 0) z = s.orbit.psi x) :
    Shot s b x ((jac s.orbit.psi x).tp.mv (-cov (s.glass (s.orbit.psi x)) 0 z.2)) := by
  let p := backPort s t (flow s.glass 0 (x 0) t z)
  obtain ⟨a, ha, e⟩ := aim_label hf.good.metric.eventually_temporal.self_of_nhds hf.good.snd_ne
  have u : flow s.glass 0 p.time (x 0) (s.aim p) = dil a z := by
    rw [show s.aim p = _ from e]
    rw [show p.time = t from rfl, hf.symm.flow_dil ha, hf.flow_symm]
  have ey : p.hit s.glass (x 0) = s.orbit.psi x := by
    change event _ (flow _ _ _ _ (s.aim p)) = _
    rw [u]; exact he
  refine shoot_ready hs home cover hr ht ey ⟨a, ha, ?_⟩
  change (jac _ _).tp.mv (-cov (s.glass (p.hit s.glass (x 0))) 0
    (flow s.glass 0 p.time (x 0) (s.aim p)).2) = _
  rw [u, ey]
  have ec (g : Mat 4) : cov g 0 (dil a z).2 = a • cov g 0 z.2 := by
    simpa [Ray.dil] using cov_dil g 0 ha.le z.2
  rw [ec, ← smul_neg, Mat.mv_smul]

/-- Room to place the vertex anywhere close to the site: flow out a little. -/
lemma shoot_near (pil : s.Pilot (x 0) z)
    (hr : ∀ᶠ p in 𝓝 (backPort s (x 0) z), p.2 ∈ shell 3 → Ready s b p) :
    ∀ᶠ w in 𝓝 z, event (x 0) w = s.orbit.psi x →
      Shot s b x ((jac s.orbit.psi x).tp.mv (-cov (s.glass (s.orbit.psi x)) 0 w.2)) := by
  let path (z : Phase 3) (t : ℝ) := flow s.glass 0 (x 0) t z
  have hf := (pil.self_seg hs).flows
  have e : Tendsto (fun r => (x 0, r.1, r.2)) (𝓝 (x 0, z)) (𝓝 (x 0, x 0, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have cw : Tendsto (fun r => path r.2 r.1) (𝓝 (x 0, z)) (𝓝 z) := by
    simpa [Function.comp_def] using hf.reg.continuousAt.tendsto.comp e
  have ca : Tendsto (fun r => event r.1 (path r.2 r.1)) (𝓝 (x 0, z)) (𝓝 (event (x 0) z)) := by
    have h := (event_reg _ _).continuousAt.tendsto.comp (continuousAt_fst.tendsto.prodMk_nhds cw)
    exact h
  have gt := temporal_clear (pil.clear hs)
  have cb : Tendsto (fun r => backPort s r.1 (path r.2 r.1)) (𝓝 (x 0, z))
      (𝓝 (backPort s (x 0) z)) := by
    have h := ca.prodMk_nhds
      ((gt.eventually_temporal.self_of_nhds.label_reg pil.ne).continuousAt.tendsto.comp
        ((gt.smooth.continuousAt.tendsto.comp ca).prodMk_nhds cw.snd_nhds))
    exact h
  have h := (e.eventually hf.eventually).and (cb.eventually hr)
  rw [nhds_prod_eq] at h
  obtain ⟨t, ht, hw⟩ := (frequently_gt_nhds (x 0)).and_eventually h.curry |>.exists
  filter_upwards [hw]
  rintro w ⟨hf', hr'⟩
  exact shoot_flow hs home cover ht hf' (hr'
    (hf'.good.metric.eventually_temporal.self_of_nhds.label_mem hf'.good.snd_ne))

omit [c.Ready] hs home cover in
lemma gate_of_sheet {g A : Mat 4} (ht : Temporal g) (hd : A.det ≠ 0)
    (he : s.G .inner x = g.pull A)
    {v : X 3} (hv : v ≠ 0)
    (shots : ∀ᶠ w in 𝓝 v, Shot s b x (A.tp.mv (-cov g 0 w))) :
    Gate s b x := by
  -- The map q ↦ Aᵀ(-q) identifies cotangent null cones.
  let L : Pt ≃L[ℝ] Pt := (ContinuousLinearEquiv.neg ℝ).trans (A.tp.equiv (by simpa))
  have map (q : Pt) : L q = A.tp.mv (-q) := rfl
  have cone (q : Pt) : (s.G .inner x).inv.bil (L q) (L q) = g.inv.bil q q := by
    rw [map, he, Mat.inv_pull_bil _ hd]
    simp

  have rad := (radicand_zero_pos ht).mpr hv
  have pos := vel_pos ht rad
  let ξ := cov g 0 v
  have tail : X.tail ξ = v := X.tail_cons ..
  have ne : ξ ≠ 0 := fun e => hv (by rw [← tail, e]; rfl)
  refine ⟨L ξ, (map_ne_zero_iff L L.injective).mpr ne, ?_, ?_⟩
  · simpa [cone, ξ] using inv_bil_cov ht rad.le

  -- Near ξ every null q is reconstructed from its spatial component.
  have near : Tendsto X.tail (𝓝 ξ) (𝓝 v) := tail ▸ X.continuous_tail.tendsto ξ
  have cont : Continuous (fun q => g.inv.mv q 0) :=
    (continuous_apply 0).comp g.inv.clm.continuous
  rw [← L.map_nhds_eq, eventually_map]
  filter_upwards [near.eventually shots, cont.continuousAt.eventually (le_mem_nhds pos)]
    with q shot hq e
  rw [cone] at e
  rwa [map, ← cov_tail ht (e.trans (neg_zero.symm)) hq]

lemma shoot (ey : p.1 = s.orbit.psi x) (hu : p.2 ∈ shell 3)
    (hr : ∀ᶠ q in 𝓝 p, q.2 ∈ shell 3 → Ready s b q) : Gate s b x := by
  have e : p.time = x 0 := by simp [Port.time, ey]
  have pil := hs.aim_pilot ((hr.self_of_nhds hu).1.sight 0).inside (ne_zero_of_mem_shell hu)
  rw [e] at pil
  have ep : event (x 0) (s.aim p) = p.1 := by rw [← e]; exact Sky.event_phase ..
  have hg := (temporal_clear (pil.clear hs)).eventually_temporal.self_of_nhds
  rw [ep] at hg
  have eb : backPort s (x 0) (s.aim p) = p := by
    rw [backPort, ep]
    simp [aim, Sky.phase, hg.label_skyMom, ang_of_mem hu]
  rw [ey] at hg
  have near := shoot_near hs home cover pil (eb.symm ▸ hr)

  have ch := hs.winds.charted
  have pull : pullMetric s.orbit.psi s.glass = s.G .inner := by
    rw [glass_align]
    exact ch.pull_unchart
  refine gate_of_sheet hg (ch.unchart x).det (congrFun pull.symm x) pil.ne ?_
  have h : Tendsto (fun w => ((s.aim p).1, w)) (𝓝 (s.aim p).2) (𝓝 (s.aim p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (h.eventually near).mono fun _ hw => hw (ep.trans ey)

-- end internal

end GateBox

/-- Testable ray tubes through the site as an off-vertex point, for
an open set of directions; use any larger compact box including
the base support. -/
public theorem gate_box (c : Source.Config) [c.Ready] (v : Rates) (d : Passage.Design) :
    ∃ K : Set (X 3), IsCompact K ∧ (∀ x ∈ K, X.tail x ≠ 0) ∧
      ∀ s : Station c, s.Good → s.v = v → s.Roomy d →
      ∀ b : Set (X 3), IsCompact b → (∀ x ∈ b, X.tail x ≠ 0) →
        K ⊆ b → tsupport s.profile ⊆ b →
        GateBox.Gate s b d.site := /-impl-/ by
  obtain ⟨K, hK, ho, h⟩ := site_box c v d
  refine ⟨K, hK, ho, ?_⟩
  intro s hs hv hd b bc bo hb cover
  obtain ⟨p, ey, hu, hr⟩ := h s hs hv hd
  obtain ⟨_, home⟩ := hs.exists_home bc bo
  apply GateBox.shoot hs home cover ey hu
  filter_upwards [hr] with q hq hqu
  exact ⟨(hq hqu).1.toLineup, interior_mono hb (hq hqu).2.1⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
