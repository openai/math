module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Smoke
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Echoes
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header.Rare
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Beam laws, completed

We specialize transfer to the constant header. In particular we bound the
future excursion cost uniformly, using compactness modulo periods and the
closed-sector condition. Sights are relatively open; the polar exception
calculation then gives beams.
-/

set_option autoImplicit false
noncomputable section

open SmoothBranching
open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar Set Filter SmoothBranching.Ultra Smoke
open scoped Topology

variable [SiteCore] [HeaderFace] [HeaderWeak] [Sector.API] [ChangeAPI] [BasinAPI]
    {φ : Farm} {r : ℝ} {s : Shell} {z : V 4} {p : V 3}

namespace Header
open SmoothBranching.Ultra.Extensions

variable (hs : Header φ r s)
include hs

private def Budget (φ : Farm) (r : ℝ) (s : Shell) (C : ℝ) : Prop :=
  ∀ z p x, z 0 ∈ Icc 0 s.P → rad p = 1 →
    Sight φ s z p → FakeX r s z p x → ofI z 0 ≤ x 0 → 2 * |toI x 0 - z 0| ≤ C

omit [BasinAPI] [ChangeAPI] in
private lemma budget : ∃ C, Budget φ r s C := by
  suffices ∀ᶠ C in atTop, Budget φ r s C from this.exists
  refine eventually_iff_near.mpr fun C hc => ?_
  refine ev_forall.mpr fun z => ev_forall.mpr fun p => ev_forall.mpr fun x => ?_
  refine ev_imp.mpr fun hz => ev_imp.mpr fun hr => ev_imp.mpr fun hp => ?_
  refine ev_imp.mpr fun hx => ev_imp.mpr fun ht => ?_
  obtain ⟨t, -, hz⟩ := isCompact_Icc.exists_near hz
  obtain ⟨w, hw, hn⟩ := (isCompact_rad_le φ.rho).exists_near (x := sp z) (hp.mono (·.tube))
  have hz : Near (𝓝 (tx t w)) z := by simpa using point hz hn
  obtain ⟨q, hq, hqn⟩ := (isCompact_rad_eq 1).exists_near hr
  have hne := rad_pos_iff.mp (show 0 < rad q by simp [show rad q = 1 from hq])
  have hd := hqn.map (contDiffAt_dir (k := 0) hne).continuousAt
  have ha := Sight.allowed_of (φ := φ) (z := tx t w) (by rwa [sp_tx]) hne (ge_of_tendsto
    ((hs.farm.sector.cont.tendsto _).comp ((space hz).tendsto.prodMk_nhds hd.tendsto.neg))
    (hp.mono fun m => m.score.le))
  obtain ⟨x₀, hx, hn⟩ :=
    (hs.strongLimit hs.coated.strong_const).physical_future ha hz hqn hx ht
  have hi := hn.map (contDiffAt_toI (hs.porch_domI hx.mem)).continuousAt
  have hn := (((time hi).tendsto.sub (time hz).tendsto).abs.const_mul 2)
  obtain ⟨b, hb⟩ := exists_gt (2 * |toI x₀ 0 - tx t w 0|)
  exact ((hn.eventually (ge_mem_nhds hb)).and (near_atTop.mp hc b)).mono fun _ m => m.1.trans m.2

omit [HeaderWeak] [Sector.API] in
private lemma cheap {C : ℝ} (hb : Budget φ r s C) (hp : Sight φ s z p)
    {x} (hx : ReachX r s z p x) (ht : ofI z 0 ≤ x 0) : 2 * |toI x 0 - z 0| ≤ C := by
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hs.P_pos (z 0) 0
  have hz : (z + tx (k * s.P) 0 : V 4) 0 ∈ Icc 0 s.P :=
    Ico_subset_Icc_self (by simpa [zsmul_eq_mul] using hk)
  have he := coord_scale (hs.porch_domI hx.mem) (k * s.P)
  have ht' : ofI (z + tx (k * s.P) 0) 0 ≤ (Real.exp (-(k * s.P)) • x) 0 := by
    have eq : ofI (z + tx (k * s.P) 0) = Real.exp (-(k * s.P)) • ofI z := by
      simpa using place_shift .i z (k * s.P)
    rw [eq]
    exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
  have hq := (hs.echo_sight k).mpr hp
  have hf := (hs.sight_fake_x hq).mp ((hs.echo_reach_x k).mpr hx)
  simpa [he] using hb _ _ _ hz (rad_dir hp.ne) (hq.of_dir (dir_eq (rad_dir hp.ne)))
    (RayOn.dir_iff.mpr hf) ht'

private lemma bounded (hp : Sight φ s z p) (x : V 4)
    (hx : ReachX r s z p x) (ht : ofI z 0 ≤ x 0) :
    |toI x 0 - z 0| < sightCost φ r s / 2 := by
  obtain ⟨C, hb⟩ := hs.budget
  rw [lt_div_iff₀ (by norm_num), mul_comm]
  apply lt_add_of_pos_of_le (by norm_num : (0:ℝ) < 2)
  refine le_csSup ⟨C, ?_⟩ ⟨z, p, x, hp, hx, ht, rfl⟩
  rintro _ ⟨_, _, _, hp, hx, ht, rfl⟩
  exact hs.cheap hb hp hx ht

variable [GentleTransferAPI]

private lemma local_sight (hp : Sight φ s z p) :
    ∀ᶠ w in 𝓝 (z, p), rad (sp w.1) ≤ φ.rho →
      Sight φ s w.1 w.2 ∧ (Beam φ s z p → Beam φ s w.1 w.2) := by
  refine eventually_iff_near.mpr fun w hw => ev_imp.mpr fun ht => ?_
  have h := Drift.mk (hs.strongLimit hs.coated.strong_const)
    hp hw.tendsto.fst_nhds hw.tendsto.snd_nhds ht
  have hp' := h.sight (.of_disjoint (.of_forall (fun [_] => subset_rfl))
    (disjoint_left.mpr fun _ hm => hp.clean_fake ((hs.sight_fake_i hp).mp hm.1)))
  exact hp'.and (ev_imp.mpr fun hb => h.beam (ev_const.mp hb) hp')

private lemma local_port (hp : Port φ s z) : ∀ᶠ y in 𝓝 z, Port φ s y := by
  obtain ⟨ht, p, hp⟩ := hp
  filter_upwards [(continuous_rad.comp (spCLM 3).continuous).continuousAt.eventually
    (gt_mem_nhds ht), (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (hs.local_sight hp)] with y ht hm
  exact ⟨ht, p, (hm (le_of_lt ht)).1⟩

private lemma often [ArenaAPI] [LabelAPI] (hp : Sight φ s z p) :
    ∃ᶠ q in 𝓝 p, Beam φ s z q :=
  ((hs.polar_frequently hp.tube hp.ne).and_eventually
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hs.local_sight hp))).mono
    fun _ m => ⟨(m.2 hp.tube).1, m.1.1, m.1.2⟩

end Header

public theorem makeBeam [ArenaAPI] [LabelAPI] [LensAPI] [GentleTransferAPI] :
    BeamAPI where
  rayOn_dir := RayOn.dir_iff
  laws hs := {
    score_in := hs.polar_in
    score_out := hs.polar_out
    visionI hp := hs.sight_vision_i hp
    visionX hp := hs.sight_vision_x hp (hs.bounded hp)
    sight_shift := hs.echo_sight
    beam_shift k := hs.echo_beam k
    port_shift := hs.echo_port
    reachI_shift := hs.echo_reach_i
    reachX_shift := hs.echo_reach_x
    clearI_shift := hs.echo_clear_i
    clearX_shift := hs.echo_clear_x
    sight_nhds hp := (hs.local_sight hp).mono fun _ m ht => (m ht).1
    beam_nhds hp := (hs.local_sight hp.sight).mono fun _ m ht => (m ht).2 hp
    port_nhds := hs.local_port
    frequently_beam := hs.often
    port_beam := by
      rintro _ ⟨_, _, hp⟩
      exact (hs.often hp).exists
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cal.makeBeam

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
