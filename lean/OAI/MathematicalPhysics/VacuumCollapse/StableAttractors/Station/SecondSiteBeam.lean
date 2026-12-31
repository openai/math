module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondEncounter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Cut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCommon -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindHorizon -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI

-- internal

/-!
# Beam at the installation site

The Passage flight tube has a fan cone at the site. We show the
good flights in this cone give `Defensible` singleton lineups (rank,
avoidance and protection); also a record box and clearance guarantees
across stations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

open scoped Accelerate FastAdditive
set_option autoImplicit false

noncomputable section

open Set Filter Topology Kernel Cyl Ray

public lemma aim_label {c : Source.Config} {s : Station c} {t : ℝ} {z : Phase 3}
    (hg : Temporal (s.glass (event t z))) (hz : z.2 ≠ 0) :
    ∃ r > 0, s.aim (event t z, Sky.label (s.glass (event t z)) z.2) = Ray.dil r z := /-impl-/ by
  rw [aim, ang_of_mem (hg.label_mem hz)]
  exact Sky.phase_label hg hz

-- begin internal

namespace SiteBeam
open Passage Wedge
set_option linter.unusedSectionVars false -- uniform [c.Ready] and Fan

variable {c : Source.Config} [c.Ready] {s : Station c}
  {p : Port} {d : Design} {z : Phase 3} {t : ℝ}

lemma secant_rank {p : X 3} {f : X 3 → X 3} {a b : ℝ} (ha : 0 < a)
    (df : DifferentiableAt ℝ f p) (hp : p ∈ shell 3)
    (h : ∀ q ∈ shell 3, a * dist q p ≤ b * dist (f q) (f p)) :
    SkyRank f p := by
  intro v hv hv'
  have hn := ne_zero_of_mem_shell hp
  let x (r : ℝ) := p + r • v
  let q := ang ∘ x
  have dx : HasDerivAt x v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have x0 : x 0 = p := by simp [x]
  have q0 : q 0 = p := by simp [q, x0, ang_of_mem hp]
  have dq : HasDerivAt q v 0 := by
    have da := (differentiableAt_ang hn).hasFDerivAt.comp_hasDerivAt_of_eq 0 dx x0.symm
    rwa [fderiv_ang_of_mem hp, tanPart_of_dot hv] at da
  have dz : HasDerivAt (f ∘ q) 0 0 :=
    hv' ▸ df.hasFDerivAt.comp_hasDerivAt_of_eq 0 dq q0.symm
  have : a * ‖v‖ ≤ b * ‖(0 : X 3)‖ := by
    apply le_of_tendsto_of_tendsto (dq.tendsto_slope.norm.const_mul a)
      (dz.tendsto_slope.norm.const_mul b)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (dx.continuousAt.eventually_ne (by rw [x0]; exact hn))] with r hr
    simp only [slope_def_module, q0, norm_smul, Function.comp_apply, ← dist_eq_norm]
    rw [mul_left_comm, mul_left_comm b]
    exact mul_le_mul_of_nonneg_left (h _ (ang_mem hr)) (norm_nonneg _)
  by_contra hn'
  exact (mul_pos ha (norm_pos_iff.mpr hn')).not_ge (by simpa using this)

abbrev actual (s : Station c) (p : Port) := s.euler p.time (s.aim p)

abbrev start (s : Station c) (p : Port) := dir (actual s p)

/-- Actual is the Eulerian phase. Fan uses its normalized direction `start`,
so is open in the port variable and doesn't require that sky argument
on sphere. -/
structure Fan (s : Station c) (d : Design) (p : Port) : Prop where
  good : s.Good
  room : s.Roomy d
  ne : p.2 ≠ 0
  time : |p.time - d.time| < d.τ / 2
  site : dist (s.orbit.phi p.1) d.site < d.gateRadius
  fan : dist (start s p).2 d.fan < d.gateRadius

local notation "Z" => (start s p)

abbrev leg (s : Station c) (p : Port) (t : ℝ) :=
  Segment s.glass p.time t (s.aim p) (tube 1)

abbrev crossing (s : Station c) (p : Port) := s.airCross p.time (s.aim p)

namespace Fan
variable (h : Fan s d p)
include h

lemma B₁ : 1 ≤ d.B := (by norm_num : (1 : ℝ) ≤ 2).trans h.room.tube.large

lemma B : 0 < d.B := zero_lt_one.trans_le h.B₁

lemma event_start : event p.time Z = s.orbit.phi p.1 :=
  (h.good.event_euler _ _).trans (congrArg _ (Sky.event_phase ..))

lemma region : s.orbit.phi p.1 ∈ closure d.district.region :=
  subset_closure (h.room.tube.site _ h.site.le)

lemma size : len Z.1 ≤ 0.4 := by
  have hr := (h.room.tube.region _ h.region).1
  rw [← h.event_start] at hr
  simpa [event, rad] using hr.le

lemma ball : Z.1 ∈ ball 1 := h.size.trans (by norm_num)

lemma inside : s.airGap p.1 < 0 := (h.room.tube.region _ h.region).2.1

lemma temporal : TemporalAt ⊤ s.glass p.1 := temporal_clear (h.good.clear_inside h.inside)

lemma pilot : s.Pilot p.time (s.aim p) := h.good.aim_pilot h.inside h.ne

lemma actual_ne : (actual s p).2 ≠ 0 := h.good.euler_ne.mpr h.pilot.ne

lemma pos : 0 < freq (actual s p) := freq_pos.mpr h.actual_ne

lemma freq_one : freq Z = 1 := freq_dir h.actual_ne

lemma start_ne : Z.2 ≠ 0 := ne_zero_of_mem_shell h.freq_one

lemma exits : Exits s.G p.time Z :=
  (h.room.tube.exits _ _ (by rw [h.event_start]; exact h.region) h.freq_one).1

lemma cone :
    Z.2 ∈ d.district.corridor (event p.time Z) ∧ Brief s.G (s.H .inner) d p.time Z :=
  h.room.tube.fanCone _ _ h.freq_one (h.event_start.symm ▸ h.site.le) h.fan.le

lemma run : Run s.G (s.H .inner) s.zoom d p.time Z :=
  h.room.tube.run _ _ h.freq_one (.inl (subset_closure
    ⟨h.event_start.symm ▸ h.room.tube.site _ h.site.le, h.cone.1⟩))

lemma takeoff (ht : t ≤ s.reach p) : leg s p t := h.pilot.flight h.good ht

lemma unit_seg (ht : leg s p t) : Segment (s.G .inner) p.time t Z (tube 1) :=
  (h.good.euler_segment.mpr ht).to_dil (inv_pos.mpr h.pos)

lemma unit_hit (ht : leg s p t) :
    s.orbit.phi (p.hit s.glass t) = event t (flow (s.G .inner) 0 p.time t Z) :=
  (h.good.euler_land ht).trans (by
    unfold start dir actual
    rw [(h.good.euler_segment.mpr ht).flows.flow_dil (inv_pos.mpr h.pos)]
    rfl)

lemma good3 : Cyl.Good 3 s.G := h.good.biAttractor.good.of_le (by decide)

lemma time_le (ht : leg s p t) : t ≤ endTime s.G p.time Z :=
  (h.exits.inner_iff h.good3).mp (h.unit_seg ht)

lemma begin_lt : p.time < s.reach p := h.pilot.time_gt h.good

lemma brief : s.reach p < p.time + d.τ / 4 := by
  have ht := h.takeoff le_rfl
  apply h.cone.2 _ (h.time_le ht)
  rw [← h.unit_hit ht]
  exact ((h.pilot.land_le h.good ht).mpr le_rfl).trans h.room.tube.buffer.le

lemma brief' : s.reach p < p.time + d.τ :=
  h.brief.trans (by gcongr; exact div_lt_self h.room.tube.time (by norm_num))

/-! ### Rank -/

lemma rank_unit (ht : t ≤ s.reach p) (hn : t ≠ p.time) :
    SkyRank (fun q => (flow (s.G .inner) 0 p.time t (Z.1, q)).1) Z.2 := by
  have hf := (h.unit_seg (h.takeoff ht)).flows
  rcases hn.lt_or_gt with hl | hl
  · exact (vert_projects_iff hf).mp (h.run.past t hl)
  have ha : |t - p.time| ≤ d.τ := by
    rw [abs_of_pos (sub_pos.mpr hl)]
    exact sub_le_iff_le_add'.mpr (ht.trans h.brief'.le)
  exact secant_rank (abs_pos.mpr (sub_ne_zero.mpr hn)) (Good.diff_sky hf) h.freq_one
    (fun q hq => h.room.tube.short.sky _ _ ha _ _ _ h.size hq h.freq_one)

lemma rank (ht : t ≤ s.reach p) (hn : t ≠ p.time) :
    SkyRank (fun q => (flow (s.G .inner) 0 p.time t ((actual s p).1, q)).1) (actual s p).2 := by
  have df := Good.diff_sky (h.good.euler_segment.mpr (h.takeoff ht)).flows
  rw [← len_smul_ang (actual s p).2] at df ⊢
  refine (h.rank_unit ht hn).scale h.pos df ?_
  have hc : Tendsto (fun q => (p.time, t, Z.1, q)) (𝓝 Z.2) (𝓝 (p.time, t, Z)) := by
    apply ContinuousAt.tendsto; fun_prop
  filter_upwards [hc.eventually (h.unit_seg (h.takeoff ht)).flows.eventually] with q hq
  have e := congrArg Prod.fst (hq.flow_dil h.pos)
  exact e

lemma past : PastRank s.G s.H p.time (actual s p) := by
  rw [← dil_dir (actual s p)]
  refine h.good.biAttractor.past_scale ?_ h.ball h.start_ne h.pos
  have df := (h.good.attract_in.label_fixed_reg p.time h.ball h.start_ne).differentiableAt (by decide)
  intro v hv e
  apply h.run.rank v hv
  apply (h.good.winds.y_kernel _ h.run.basin h.ball _).mpr
  exact ((((Moves.const Z.2 v Z.1).pair (.id ..)).trans (.of_diff df)).velocity).symm.trans e

lemma local_time : |p.time - d.time| ≤ d.τ :=
  (h.time.trans (half_lt_self h.room.tube.time)).le

lemma begin_pos : 0 < p.time := (h.room.window _ h.local_time).1

lemma stop_lt : s.reach p < s.L :=
  have hi : |s.reach p - d.time| ≤ d.τ :=
    abs_le.mpr ⟨(abs_le.mp h.local_time).1.trans (by gcongr; exact h.begin_lt.le),
      by linarith only [h.room.tube.time, h.brief, (abs_lt.mp h.time).2]⟩
  (h.room.window _ hi).2.trans (sub_one_lt _)

end Fan

/-! ### Common record box

The tube bounds the asymptotic label when
scaled to launch time, and bounds its angular projection away from zero.
-/

def box (d : Design) (v : Rates) :=
  (fun q => Wedge.dil v (depth v q.1 0) q.2) ''
    (Metric.closedBall d.time d.τ ×ˢ
      (Metric.closedBall 0 d.B ∩ {x | (max 1 d.B)⁻¹ ≤ ‖X.tail x‖}))

lemma compact_box (d : Design) (v : Rates) : IsCompact (box d v) := by
  apply IsCompact.image
  · exact (isCompact_closedBall ..).prod ((isCompact_closedBall ..).inter_right
      (isClosed_le continuous_const (by fun_prop)))
  · apply continuous_pi; intro i
    simp_rw [dil_apply, depth_rpow]
    fun_prop

lemma box_y {v : Rates} {x : X 3} (hx : x ∈ box d v) : X.tail x ≠ 0 := by
  obtain ⟨⟨u, x⟩, ⟨_, _, hx⟩, rfl⟩ := hx
  rw [tail_dil]
  intro e
  have hn : 0 < ‖X.tail x‖ := lt_of_lt_of_le (by positivity) hx
  apply norm_pos_iff.mp hn
  rw [← adil_inv_adil (b := v) (θ := X.tail x) (hd := depth_pos v u 0), e, adil_zero]

namespace Fan
variable (h : Fan s d p)
include h

lemma record_mem : s.record p ∈ box d s.v := by
  let q := (s.zoom.label p.time p.time Z).1
  have hb : ‖q‖ ≤ d.B := by
    apply le_of_tendsto (h.run.basin.tendsto p.time).fst_nhds.norm
    filter_upwards [eventually_le_atBot _] with t ht
    exact (h.run.bounds t ht).2.1
  refine ⟨(p.time, q), ⟨?_, by simpa using hb, ?_⟩, ?_⟩
  · simpa [Real.dist_eq] using h.local_time
  · change (max 1 d.B)⁻¹ ≤ _
    rw [max_eq_right h.B₁]
    exact h.run.label
  · change _ = (s.zoom.label 0 p.time (actual s p)).1
    conv_rhs => rw [← dil_dir (actual s p), h.run.basin.label_dil 0 h.pos,
      h.run.basin.label_change 0 p.time]
    rfl

lemma tail : s.airLabel p.time (s.aim p) ∉ s.poles := by
  rw [h.good.fair_iff (h.pilot.tube_mem h.good) h.pilot.ne]
  refine ⟨?_, box_y h.record_mem⟩
  change s.zoom.Basin p.time (actual s p)
  rw [← dil_dir (actual s p)]
  exact h.run.basin.dil h.pos

lemma sample (ht : leg s p t) : (s.zoom.sample p.time p.time Z t).1 =
    Wedge.dil s.v (depth s.v p.time t)⁻¹ (X.tail (p.hit s.glass t) - focus) := by
  rw [← h.good.solves.charts.psi_phi (p.hit s.glass t), h.unit_hit ht]
  rfl

lemma shallow (ht : leg s p t) : s.Shallow d (s.orbit.phi (p.hit s.glass t)) := by
  left
  refine ⟨depth s.v p.time t, depth_pos .., ?_⟩
  rw [h.good.solves.charts.psi_phi, ← h.sample ht]
  have hb := h.run.bounds t (h.time_le ht)
  exact ⟨hb.1, hb.2.1, hb.2.2.1⟩

/-! ### Protection and clearance

Long period vs. shallow bound rules out self-encounters. And genuine
achronality out to the crossing, by brevity. -/

lemma long {u} (hu : t + s.L ≤ u) (i) :
    d.B ^ 2 < depth s.v t u ^ wt s.v i := by
  have hw := h.good.source.weights
  obtain ⟨j, hj⟩ : ∃ j, αs s.v j ≤ wt s.v i := by
    induction i using Fin.cases with
    | zero => exact ⟨0, by simpa only [wt_succ, wt_zero] using (hw.wt_mem (Fin.succ 0)).2⟩
    | succ j => exact ⟨j, by simp⟩
  rw [depth_rpow]
  apply lt_of_le_of_lt (pow_le_pow_right₀ h.B₁ (by decide : 2 ≤ 100))
  apply (h.room.long.slow j).trans_le
  rw [Real.exp_le_exp, mul_div_assoc]
  have hk := h.good.source.pos
  have hb : αs s.v j * s.v.κ = s.v.b j := div_mul_cancel₀ _ hk.ne'
  rw [← hb]
  have hp := (hw.wt_mem i).1
  have hl := h.good.pos
  gcongr
  linarith

lemma delay {u} (ht : leg s p t) (hu : leg s p u)
    (he : X.tail (p.hit s.glass t) = X.tail (p.hit s.glass u)) :
    u < t + s.L := by
  by_contra! hn
  let R t := (s.zoom.sample p.time p.time Z t).1
  have e : Wedge.dil s.v (depth s.v t u) (R u) = R t := by
    unfold R
    rw [h.sample ht, h.sample hu, he, depth_inv, depth_inv,
      dil_dil (hd := (depth_pos ..).le) (he := (depth_pos ..).le), depth_mul]
  apply (h.run.bounds u (h.time_le hu)).1.not_gt
  apply (pi_norm_lt_iff (inv_pos.mpr h.B)).mpr
  intro i
  have hi := h.long hn i
  apply (mul_lt_mul_iff_right₀ ((sq_nonneg _).trans_lt hi)).mp
  calc
    _ = ‖(R t) i‖ := by
      rw [← e, dil_apply, norm_mul, Real.norm_of_nonneg ((sq_nonneg _).trans hi.le)]
    _ ≤ d.B := (norm_le_pi_norm _ _).trans (h.run.bounds t (h.time_le ht)).2.1
    _ < _ := by rwa [lt_mul_inv_iff₀ h.B, ← sq]

lemma short_echo {n : ℤ} {t u : ℝ} (e : u = t + n * s.L) (ht : t < u + s.L)
    (hu : u < t + s.L) : n = 0 := by
  have h₁ : (-1 : ℝ) < n := (mul_lt_mul_iff_left₀ h.good.pos).mp (by linarith)
  have h₂ : (n : ℝ) < 1 := (mul_lt_mul_iff_left₀ h.good.pos).mp (by linarith)
  norm_cast at h₁ h₂
  omega

lemma miss {x : X 4} {n : ℤ} (hx : x ∈ s.rimArc p)
    (he : s.step n x ∈ s.rimArc p) : n = 0 := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨u, hu, e⟩ := he
  have ex : X.tail (p.hit s.glass u) = X.tail (p.hit s.glass t) := by rw [e]; simp [step]
  have h₁ := h.delay (h.takeoff hu) (h.takeoff ht) ex
  have h₂ := h.delay (h.takeoff ht) (h.takeoff hu) ex.symm
  apply h.short_echo _ h₁ h₂
  simpa [step, Port.hit, Sky.hit, event] using congrFun e 0

lemma no_link (n : ℤ) (hz : event p.time z = s.orbit.phi p.1) (ht : p.time < t)
    (hf : Segment (s.G .inner) p.time t z (tube 1)) :
    event t (flow (s.G .inner) 0 p.time t z) ≠ s.step n (s.orbit.phi p.1) := by
  have hp := hf.flows.freq_start
  have hex := h.room.tube.exits p.time (dir z) (show event p.time z ∈ _ from hz.symm ▸ h.region)
    (freq_dir (freq_pos.mp hp))
  have he := ((hex.1.inner_iff h.good3).mp (hf.to_dil (inv_pos.mpr hp))).trans hex.2
  intro e
  have et : t = p.time + n * s.L := by simpa [event, step, Port.time] using congrArg (· 0) e
  have hn := h.short_echo et (by linarith [h.good.pos])
    (by linarith [h.room.long.time, h.room.tube.time, h.B])
  simp [hn, ht.ne'] at et

lemma protected_arc : ∀ᶠ t in 𝓝[>] (s.reach p),
    ¬ Ch (s.G .inner) (s.orbit.phi p.1) (s.orbit.phi (p.hit s.glass t)) := by
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Icc_mem_nhds h.begin_lt h.brief'] with t ht
  have Δ : |t - p.time| ≤ d.τ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact sub_le_iff_le_add'.mpr ht.2
  have hf := (h.room.tube.short.good _ _ Δ Z h.size h.freq_one).1
  have ha : Segment (s.G .inner) p.time t (actual s p) (tube 1) := by
    rw [← dil_dir (actual s p)]
    exact hf.to_dil h.pos
  rw [← h.event_start, h.unit_hit (h.good.euler_segment.mp ha)]
  exact h.room.tube.short.not_ch (h.good.biAttractor.good.side _) ht h.size h.freq_one

lemma quiet : s.Quiet p.1 := by
  have hc := h.good.solves.charts
  have r := continuous_iff_continuousAt.mpr (fun t => (hc.ray_reg t).continuousAt)
  apply h.good.quiet (continuous_id'.dist (r.comp (continuous_apply 0))) _ h.room.channels
  · exact lt_trans (h.room.tube.region _ h.region).2.2
      (by simpa [two_mul] using h.room.tube.positive)
  · intro x
    have e := hc.ray_shift 1 (x 0)
    rw [Int.cast_one, one_mul] at e
    simp [show s.L = s.orbit.L from rfl, e]

lemma defensible (hu : p.2 ∈ shell 3) (hx : crossing s p ∉ s.poles) :
    s.Defensible (fun _ : Fin 1 => p) := by
  unfold crossing at hx
  have hs : s.Sight p :=
    ⟨hu, h.inside, h.quiet, h.tail, fun e => hx (e.symm ▸ h.good.north_pole), fun _ => h.rank, h.past⟩
  exact {
    sight := fun _ => hs
    miss := fun _ _ _ _ h₁ h₂ => ⟨Subsingleton.elim .., h.miss h₁ h₂⟩
    distinct := fun _ _ n e => ⟨Subsingleton.elim .., hs.record_unique h.good n e⟩
    start := fun _ => h.begin_pos
    stop := fun _ => h.stop_lt
    times := fun _ _ _ => Subsingleton.elim ..
    pole := fun _ => hx
    protected_arc := fun _ => h.protected_arc
    no_link := fun _ _ n => h.no_link n }

/-! ### Perturb to avoid crossing poles -/

lemma rank_cross : SkyRank (fun y => crossing s (p.1, y)) p.2 := by
  have hg := h.temporal.eventually_temporal.self_of_nhds
  let f q := s.airCross p.time ((s.aim p).1, q)
  change SkyRank (fun y => f ((s.glass p.1).skyMom (ang y))) p.2
  apply Lobby.rank_port h.ne hg
  · exact DifferentiableAt.comp _ (f := fun q => (p.time, (s.aim p).1, q))
      ((h.pilot.cross_reg h.good).differentiableAt (by decide)) (by fun_prop)
  · exact fun r => h.pilot.cross_dil h.good
  · exact (h.pilot.cross_rank h.good).mp
      ((h.good.euler_rank (h.takeoff le_rfl)).mp (h.rank le_rfl h.begin_lt.ne'))

lemma aim_cont : ContinuousAt (fun q : Port => (q.time, s.aim q)) p :=
  (h.good.aim_reg h.inside h.ne).continuousAt

lemma cross_cont : ContinuousAt (crossing s) p := by
  have hh := (h.pilot.cross_reg h.good).continuousAt.tendsto.comp h.aim_cont
  exact hh

lemma near : ∀ᶠ q in 𝓝 p, Fan s d q := by
  have ha := (h.good.euler_reg _ _).continuousAt.tendsto.comp h.aim_cont
  have hb : ContinuousAt (start s) p := (dir_reg h.actual_ne).continuousAt.tendsto.comp ha
  have hc := (h.good.solves.charts.phi_reg p.1).continuousAt.comp (x := p) continuousAt_fst
  filter_upwards [continuousAt_snd.eventually_ne h.ne,
    (h.aim_cont.fst.sub continuousAt_const).abs.eventually (gt_mem_nhds h.time),
    (hc.dist continuousAt_const).eventually (gt_mem_nhds h.site),
    (hb.snd.dist continuousAt_const).eventually (gt_mem_nhds h.fan)]
    with q h₁ h₂ h₃ h₄
  exact ⟨h.good, h.room, h₁, h₂, h₃, h₄⟩

lemma avoid (hu : p.2 ∈ shell 3) :
    ∃ y ∈ shell 3, Fan s d (p.1, y) ∧ crossing s (p.1, y) ∉ s.poles := by
  have hc : Tendsto (fun y => (p.1, ang y)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_ang_of_mem hu))
  obtain ⟨y, hy, hn, hf⟩ := ((h.rank_cross.avoid h.good.poles_finite).and_eventually
    ((eventually_ne_nhds h.ne).and (hc.eventually h.near))).exists
  refine ⟨_, ang_mem hn, hf, ?_⟩
  simpa [crossing, aim, Port.time] using hy

end Fan

lemma launch (hs : s.Good) (hr : s.Roomy d) :
    ∃ p : Port, p.1 = s.orbit.psi d.site ∧ p.2 ∈ shell 3 ∧ Fan s d p := by
  let w := (X.tail d.site, d.fan)
  let z := s.align d.time w
  have hw : event d.time w = d.site := by simp [Design.site, Transmit.District.event, w, event]
  have hz : event d.time z = s.orbit.psi d.site := by rw [hs.event_align, hw]
  have he : s.euler d.time z = w := hs.euler_align ..
  have hn : z.2 ≠ 0 :=
    (hs.euler_ne (t := d.time)).mp (by rw [he]; exact ne_zero_of_mem_shell hr.tube.fan)
  have hx : s.orbit.phi (event d.time z) = d.site := by rw [hz, hs.solves.charts.phi_psi]
  have hi : s.airGap (event d.time z) < 0 := by
    rw [airGap, hx]
    exact (hr.tube.region _ (subset_closure (hr.tube.site _ (by simpa using hr.tube.radius.le)))).2.1
  have hg := (temporal_clear (hs.clear_inside hi)).eventually_temporal.self_of_nhds
  let p : Port := (event d.time z, Sky.label (s.glass (event d.time z)) z.2)
  have ht : p.time = d.time := by simp [p, event, Port.time]
  have hu : p.2 ∈ shell 3 := hg.label_mem hn
  refine ⟨p, hz, hu, hs, hr, ne_zero_of_mem_shell hu, ?_, ?_, ?_⟩
  · simpa [ht] using hr.tube.time
  · simpa [p, hx] using hr.tube.radius
  · obtain ⟨r, rp, e⟩ := aim_label hg hn
    rw [start, actual, ht, show s.aim p = _ from e, hs.euler_dil, he]
    change dist (ang (r • d.fan)) _ < _
    simpa [ang_smul rp, ang_of_mem hr.tube.fan] using hr.tube.radius

end SiteBeam

-- end internal

/-- There is a box depending only on the design and rates, such that
some port at the site works with all nearby ports for singleton beam
jobs and uses record positions in the interior of the box. Also,
all these rays remain shallow even if followed to the inner-chart rim. -/
public theorem site_box (c : Source.Config) [c.Ready] (v : Rates) (d : Passage.Design) :
    ∃ K : Set (X 3), IsCompact K ∧ (∀ x ∈ K, X.tail x ≠ 0) ∧
      ∀ s : Station c, s.Good → s.v = v → s.Roomy d →
        ∃ p : Port, p.1 = s.orbit.psi d.site ∧ p.2 ∈ shell 3 ∧
          ∀ᶠ q in 𝓝 p, q.2 ∈ shell 3 →
            s.Defensible (fun _ : Fin 1 => q) ∧ s.record q ∈ interior K ∧
            ∀ t, Segment s.glass q.time t (s.aim q) (tube 1) →
              s.Shallow d (s.orbit.phi (q.hit s.glass t)) := /-impl-/ by
  have hop : IsOpen {x : X 3 | X.tail x ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨K, hK, hi, hn⟩ := exists_compact_between (SiteBeam.compact_box d v) hop
    (fun _ => SiteBeam.box_y)
  refine ⟨K, hK, fun _ h => hn h, ?_⟩
  rintro s hs rfl hr
  obtain ⟨p, hp, hu, h⟩ := SiteBeam.launch hs hr
  obtain ⟨y, hy, hf, hx⟩ := h.avoid hu
  refine ⟨(p.1, y), hp, hy, ?_⟩
  filter_upwards [hf.near, hf.cross_cont.eventually
    (hs.poles_finite.isClosed.isOpen_compl.mem_nhds hx)] with q hq hc hqu
  exact ⟨hq.defensible hqu hc, hi hq.record_mem, fun _ => hq.shallow⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
