module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg.GeometrySkeleton
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Rig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorReset
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Threading the leg

Linearize W into a chart. This yields an exact straight cone, with
the time and depth inequalities and a radial end transition through
an exterior collar. Define a `Rig`, proving the domain assertions here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg

set_option autoImplicit false
noncomputable section
@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Coord
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching.Extensions
open scoped DecArith RealArith
open End
variable {l : Leg} {p y z : V 4} {s t : ℝ}

namespace Skeleton
variable (k : Skeleton l)

def conf (p : V 4) := k.a p ^ 2 • l.g p
def omega (p : V 4) := k.a p * l.Ω p

structure OK (p : V 4) : Prop extends k.Regular p, k.Thread p (k.W p) where
  cdW : ContDiffAt ℝ ∞ k.W p
  framed : Cartan.Framed k.conf k.b ∞ p

def O : Set (V 4) := interior {p | k.OK p}

lemma open_O : IsOpen k.O := isOpen_interior

lemma ok (hp : p ∈ k.O) : k.OK p := interior_subset hp

lemma eventually_ok : ∀ᶠ p in l.core, k.OK p := by
  filter_upwards [k.regular, k.field.thread, k.dress.framed]
    with p h hw hb using ⟨h, hw.2, hw.1, hb⟩

lemma O_K : l.K ⊆ k.O :=
  fun _ hp => mem_interior_iff_mem_nhds.mpr
    (k.eventually_ok.filter_mono (core_of_K hp))

lemma O_end [Static.API] : ∀ᶠ p in l.endFilter, p ∈ k.O :=
  (k.leg.end_near (k.eventually_ok.filter_mono core_of_end)).mono
    fun _ => mem_interior_iff_mem_nhds.mpr

lemma sink : Sink ∞ l.v k.W k.O where
  mem := k.O_K k.leg.vertex.1
  isOpen := k.open_O
  cd hp := (k.ok hp).cdW
  zero := k.field.tip.eq_of_nhds.trans k.polar.sink.zero
  derivative := k.polar.sink.derivative.congr_of_eventuallyEq k.field.tip
  low := by decide
  high := le_rfl

end Skeleton

structure Weave (l : Leg) extends Skeleton l where
  c : Sink.Chart ∞ l.v W toSkeleton.O L
  wall : ℝ
  wall_pos : 0 < wall
  wall_small : wall < 1/2000
  strip {p : V 4} : F p ∈ Icc (-wall) 0 →
    p ∈ toSkeleton.O ∧ 0 < t p ∧ 0 < l.Ω p

namespace Clock
variable (k : Clock l)

lemma band_depth (hp : k.F p ∈ Icc (-1/1000) 0) :
    l.depth p ∈ Icc (-1/100) (1/100) := by
  rw [k.depth_eq]
  constructor <;> rarith [hp.1 * k.pad_pos p, hp.2 * k.pad_pos p, (k.pad_range p).2]

lemma compact_band (r : ℝ) :
    IsCompact {p | k.F p ∈ Icc (-1/1000) 0 ∧ rad (sp p) ≤ r} := by
  obtain ⟨b, hb⟩ := k.leg.bounded
  apply (isCompact_closedBall (0 : V 4) (max (b+1) r)).of_isClosed_subset
    ((isClosed_Icc.preimage k.cd_F.continuous).inter (isClosed_le cont_r continuous_const))
  rintro p ⟨⟨hp, hp'⟩, hr⟩
  rw [mem_closedBall_zero_iff, ← tx_sp p, norm_tx, Real.norm_eq_abs]
  refine max_le_max ?_ ((norm_le_rad _).trans hr)
  have h : |l.b (sp p)| ≤ b := hb _ (k.leg.base_mem _)
  obtain ⟨h1, h2⟩ := abs_le.mp h
  obtain ⟨h3, h4⟩ := k.band_depth ⟨hp, hp'⟩
  unfold depth at h3 h4
  rw [abs_le]
  constructor <;> rarith [h1, h2, h3, h4]

end Clock

lemma Late.Ω_positive [Static.API] (h : l.Late y) :
    0 < l.Ω (l.toLeg y) ↔ 0 < Vv y := by
  rw [← h.valid.omega_pos, h.omega_eq, mul_pos_iff_of_pos_left h.factor_pos]

lemma Late.Ω_zero [Static.API] (h : l.Late y) :
    l.Ω (l.toLeg y) = 0 ↔ Vv y = 0 := by
  rw [← h.valid.omega_zero, h.omega_eq, mul_eq_zero, or_iff_right h.factor_pos.ne']

lemma Late.Ω_nonneg [Static.API] (h : l.Late y) :
    0 ≤ l.Ω (l.toLeg y) ↔ 0 ≤ Vv y := by
  rw [le_iff_lt_or_eq, h.Ω_positive, eq_comm, h.Ω_zero, eq_comm, ← le_iff_lt_or_eq]

lemma Good.weave [Static.API] [CurvatureAPI] (hl : l.Good ∞)
    {P : V 4 → Prop} (hv : ∀ᶠ p in 𝓝 l.v, P p) (M : ℝ) :
    ∃ w : Weave l, l.Middle P M w.t := by
  obtain ⟨k, hm⟩ := hl.skeleton hv M
  let P p := p ∈ k.O ∧ 0 < k.t p ∧ 0 < l.Ω p
  have hzero p (hp : k.F p = 0) : ∀ᶠ q in 𝓝 p, P q := by
    obtain ⟨x, rfl⟩ : ∃ x, p = l.base x := ⟨_, l.depth_eq_zero.mp (k.F_zero.mp hp)⟩
    have hk := k.leg.base_mem x
    have ho := k.O_K hk
    have hz := k.leg.Ω_base_pos x
    have ht := k.t_pos _ hk (fun e => hz.ne' (e ▸ k.leg.vertex.2))
    filter_upwards [k.open_O.mem_nhds ho,
      (k.ok ho).cd_t.continuousAt.eventually (lt_mem_nhds ht),
      (k.ok ho).reg.cd.continuousAt.eventually (lt_mem_nhds hz)] with q h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have he : ∀ᶠ p in l.endFilter, k.F p ≤ 0 → P p := by
    rw [end_iff]
    filter_upwards [k.leg.late, end_iff.mp k.O_end, k.F_end, end_iff.mp
      (k.t_top.eventually (lt_mem_nhds (show 0 < topTime by unfold topTime; rarith)))]
      with y h ho hf ht hz
    have hr := h.angle.rad_pos
    refine ⟨ho, ht, h.Ω_positive.mpr ?_⟩
    rw [show k.F (l.toLeg y) = _ from hf, ratioY, neg_nonpos, le_div_iff₀ hr] at hz
    unfold Vv; rarith [hr, hz]
  obtain ⟨r, hr, he⟩ := k.leg.eventually_end.mp he
  obtain ⟨d, hd, h⟩ := widen_compact (k.compact_band r) k.cd_F.continuous.neg.continuousOn
    (fun p hp h => hzero p (hp.1.2.antisymm (neg_nonpos.mp h)))
  obtain ⟨w, hw, hw'⟩ := exists_between (lt_min hd (show (0:ℝ) < 1/2000 by rarith))
  obtain ⟨wd, ws⟩ := lt_min_iff.mp hw'
  obtain ⟨c⟩ := k.sink.chart k.L
  refine ⟨⟨k, c, w, hw, ws, fun {p} hp => ?_⟩, hm⟩
  have hb : k.F p ∈ Icc (-1/1000) 0 := ⟨by rarith [hp.1, ws], hp.2⟩
  rcases le_or_gt (rad (sp p)) r with hle|hgt
  · exact h p ⟨hb, hle⟩ (show -k.F p ≤ _ from by rarith [hp.1, wd])
  · exact he p hgt (k.leg.depth_end (k.band_depth hb) (hr.trans hgt)) hp.2

/-! ### Enlarged leg -/

namespace Weave
variable (k : Weave l)

def body := l.K ∪ k.F ⁻¹' Icc (-k.wall) 0

lemma body_closed : IsClosed k.body :=
  k.leg.closed.union (isClosed_Icc.preimage k.cd_F.continuous)

lemma inO (hp : p ∈ k.body) : p ∈ k.O :=
  hp.elim (fun h => k.O_K h) (fun h => (k.strip h).1)

lemma t_body (hp : p ∈ k.body) (hn : p ≠ l.v) : 0 < k.t p :=
  hp.elim (fun h => k.t_pos _ h hn) (fun h => (k.strip h).2.1)

lemma Ω_body (hp : p ∈ k.body) : 0 ≤ l.Ω p :=
  hp.elim (fun h => k.leg.Ω_nonneg _ h) (fun h => (k.strip h).2.2.le)

lemma F_body (hp : p ∈ k.body) : -k.wall ≤ k.F p :=
  hp.elim (fun h => (neg_nonpos.mpr k.wall_pos.le).trans (k.F_K h)) And.left

lemma F_same (hp : p ∈ k.body) (hz : 0 ≤ k.F p) : p ∈ l.K := by
  rcases hp with h|h
  · exact h
  rw [l.depth_eq_zero.mp (k.F_zero.mp (h.2.antisymm hz))]
  exact k.leg.base_mem _

lemma Ω_face (hp : p ∈ k.body) (hz : l.Ω p = 0) : p ∈ l.face :=
  ⟨hp.elim id fun h => ((k.strip h).2.2.ne' hz).elim, hz⟩

lemma local_iff (hp : p ∈ k.body) (hn : p ≠ l.v) :
    ∀ᶠ q in 𝓝 p, q ∈ k.body ↔ 0 ≤ l.Ω q ∧ -k.wall ≤ k.F q := by
  have he : ∀ᶠ q in 𝓝 p, 0 ≤ k.F q → 0 ≤ l.Ω q → q ∈ l.K := by
    rcases lt_or_ge (k.F p) 0 with h|h
    · filter_upwards [k.cd_F.continuous.continuousAt.eventually (gt_mem_nhds h)]
        with q hq h using (hq.not_ge h).elim
    filter_upwards [k.leg.local_iff _ (k.F_same hp h) hn] with q hq hf hz
    exact hq.mpr ⟨k.F_nonneg.mp hf, hz⟩
  filter_upwards [he] with q hq
  refine ⟨fun h => ⟨k.Ω_body h, k.F_body h⟩, fun h => ?_⟩
  rcases le_total 0 (k.F q) with hf|hf
  · exact .inl (hq hf h.1)
  · exact .inr ⟨h.2, hf⟩

lemma tip_iff : ∀ᶠ p in 𝓝 l.v, p ∈ k.body ↔ p ∈ l.K := by
  filter_upwards [k.cd_F.continuous.continuousAt.eventually (lt_mem_nhds
    (k.F_face k.leg.vertex))] with _ h using ⟨fun hp => k.F_same hp h.le, Or.inl⟩

lemma strip_band (hp : k.F p ∈ Icc (-k.wall) 0) : k.F p ∈ Icc (-1/1000) 0 :=
  ⟨by rarith [hp.1, k.wall_small], hp.2⟩

lemma compact_r (r : ℝ) :
    IsCompact (k.body ∩ {p | rad (sp p) ≤ r}) := by
  apply ((k.leg.compact r).union (k.compact_band r)).of_isClosed_subset
    (k.body_closed.inter (isClosed_le cont_r continuous_const))
  rintro p ⟨hp, h⟩
  exact hp.imp (fun hp => ⟨hp, h⟩) (fun hp => ⟨k.strip_band hp, h⟩)

lemma t_cont : ContinuousOn k.t k.body := fun _ hp =>
  (k.ok (k.inO hp)).cd_t.continuousAt.continuousWithinAt

section
variable [Static.API]

lemma body_end {P : V 4 → Prop} (h : ∀ᶠ p in l.endFilter, P p) :
    ∃ r > l.r, ∀ p ∈ k.body, r < rad (sp p) → P p := by
  obtain ⟨r, hr, h⟩ := k.leg.eventually_end.mp h
  refine ⟨r, hr, fun p hp h' => h p h' ?_⟩
  rcases hp with hp|hp
  · exact k.leg.K_end hp (hr.trans h')
  · exact k.leg.depth_end (k.band_depth (k.strip_band hp)) (hr.trans h')

lemma compact (hs : s < topTime) : IsCompact (k.body ∩ k.t ⁻¹' Iic s) := by
  obtain ⟨r, _, h⟩ := k.body_end (k.t_top.eventually (lt_mem_nhds hs))
  exact (k.compact_r r).of_isClosed_subset
    (k.t_cont.preimage_isClosed_of_isClosed k.body_closed isClosed_Iic)
    (fun p hp => ⟨hp.1, le_of_not_gt fun h' => (h p hp.1 h').not_ge hp.2⟩)

lemma near_top {P : V 4 → Prop} (h : ∀ᶠ p in l.endFilter, P p) :
    ∃ d > 0, ∀ p ∈ k.body, topTime - d ≤ k.t p → P p := by
  obtain ⟨r, _, h⟩ := k.body_end h
  obtain ⟨a, ha, hmin⟩ := (k.compact_r r).exists_forall_le'
    (continuousOn_const.sub (k.t_cont.mono inter_subset_left))
    (fun _ hp => sub_pos.mpr (k.ok (k.inO hp.1)).lt)
  refine ⟨a/2, by rarith [ha], fun p hp ht => h p hp (lt_of_not_ge fun hle => ?_)⟩
  have hmin : a ≤ topTime - k.t p := hmin p ⟨hp, hle⟩
  rarith [ha, hmin, ht]

end

/-! ### Sweep-out by the sink field -/

variable {γ : ℝ → V 4}

lemma zero_track (h : Sink.Track k.W γ t) (hp : γ t ∈ k.O) (hn : γ t ≠ l.v)
    (hz : l.Ω (γ t) = 0) : ∀ᶠ s in 𝓝 t, l.Ω (γ s) = 0 :=
  h.zero_regular ((k.ok hp).reg.cd.of_le (by decide)) ((k.ok hp).cdW.of_le (by decide))
    ((k.ok hp).dΩ hz hn) (by
      filter_upwards [k.open_O.mem_nhds hp] with p hp using (k.ok hp).tangent) hz

lemma left_le_of_nonpos {f : ℝ → ℝ}
    (h : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s ∧ deriv f s ≤ 0) :
    ∀ᶠ s in 𝓝[<] t, f t ≤ f s := by
  obtain ⟨a, b, ht, h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have d : DifferentiableOn ℝ f (Ioo a b) :=
    fun _ hs => (h' hs).1.differentiableWithinAt
  have anti := antitoneOn_of_deriv_nonpos (convex_Ioo _ _) d.continuousOn
    (d.mono interior_subset) (fun _ hs => (h' (interior_subset hs)).2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht), self_mem_nhdsWithin]
    with s hs hlt using anti hs ht (le_of_lt hlt)

lemma backward : Sink.Backward l.v k.W k.body := by
  intro γ t h hp hn
  have ho := k.inO hp
  have hz : ∀ᶠ s in 𝓝 t, 0 ≤ l.Ω (γ s) := by
    rcases (k.Ω_body hp).eq_or_lt with e|hpos
    · exact (k.zero_track h ho hn e.symm).mono fun _ h => h.ge
    · exact ((k.ok ho).reg.cd.continuousAt.comp h.cont).eventually (le_mem_nhds hpos)
  have ct : ContinuousAt (fun s => k.F (γ s)) t :=
    k.cd_F.continuous.continuousAt.comp h.cont
  have hf : ∀ᶠ s in 𝓝[<] t, -k.wall ≤ k.F (γ s) := by
    rcases (k.F_body hp).eq_or_lt with e|hlt
    · rw [e]
      apply left_le_of_nonpos (f := fun s => k.F (γ s))
      have hneg : k.F (γ t) < 0 := e ▸ neg_neg_of_pos k.wall_pos
      filter_upwards [h.near, h.cont (k.open_O.mem_nhds ho),
        ct.eventually (gt_mem_nhds hneg)] with s hs ho' hf
      have d := hs.diff (k.cd_F.differentiable (by decide) _)
      exact ⟨d.differentiableAt, d.deriv.trans_le
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.pos.le) ((k.ok ho').slope hf.le))⟩
    · exact (ct.eventually (le_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hf, (hz.and (h.cont.eventually (k.local_iff hp hn))).filter_mono
    nhdsWithin_le_nhds] with s hf hh using hh.2.mpr ⟨hh.1, hf⟩

lemma basin [Static.API] : k.body ⊆ k.c.B := by
  have d p (hp : p ∈ k.body) :=
    (k.ok (k.inO hp)).cd_t.differentiableAt (by decide)
  have pos p (hp : p ∈ k.body) (hn : p ≠ l.v) :
      0 < fderiv ℝ k.t p (k.W p) := by
    rw [(k.ok (k.inO hp)).dt]; exact k.t_body hp hn
  intro p hp
  refine k.c.sweep (k.compact (k.ok (k.inO hp)).lt) (fun _ h => k.inO h.1)
    ?_ k.t (fun _ h => d _ h.1) (fun _ h => pos _ h.1) ⟨hp, le_refl (k.t p)⟩
  intro γ t h hm hn
  filter_upwards [k.backward h hm.1 hn, h.left_lt (d _ hm.1) (pos _ hm.1 hn)]
    with s hs ht using ⟨hs, ht.le.trans hm.2⟩

lemma time (hp : p ∈ k.c.B) : k.t p = k.c.Z p 0 := by
  rw [k.c.linear_field hp (fun _ h =>
    (k.ok (k.c.sub h)).cd_t.differentiableAt (by decide))
    (fun _ h => (k.ok (k.c.sub h)).dt), k.t_tip.fderiv_eq,
    fderiv_apply (k.polar.dZ k.polar.mem), ContinuousLinearMap.comp_apply,
    k.polar.jetZ, ContinuousLinearEquiv.coe_coe, k.L.apply_symm_apply]
  rfl

lemma time_Y (hz : z ∈ k.c.U) : k.t (k.c.Y z) = z 0 := by
  rw [k.time (k.c.to_Y hz), k.c.ZY hz]

lemma Z_tip : k.polar.Z =ᶠ[𝓝 l.v] k.c.Z := by
  have he : ∀ᶠ z in 𝓝 0, k.c.Y z ∈ k.polar.B ∧ k.W (k.c.Y z) = l.X (k.c.Y z) :=
    (k.c.dY k.c.zero_mem).continuousAt.eventually (by
      rw [k.c.Y_zero]
      exact (k.polar.isOpen.eventually_mem k.polar.mem).and k.field.tip)
  obtain ⟨a, ha, h⟩ := Metric.nhds_basis_ball.eventually_iff.mp he
  have hv := (k.c.dZ k.c.mem).continuousAt
  filter_upwards [k.c.isOpen.mem_nhds k.c.mem,
    hv (show Metric.ball 0 a ∈ _ by rw [k.c.Z_v]; exact Metric.ball_mem_nhds _ ha)]
    with p hp hnorm
  change k.c.Z p ∈ Metric.ball 0 a at hnorm
  have hr (t) (ht : t ∈ Ioc (0:ℝ) 1) :
      k.c.ray p t ∈ k.polar.B ∧ k.W (k.c.ray p t) = l.X (k.c.ray p t) := by
    apply h
    rw [mem_ball_zero_iff] at hnorm ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hnorm
  have eq : EqOn (k.polar.Z ∘ k.c.ray p) (fun t => t • k.polar.Z p) (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with he|ht'
    · beta_reduce; rw [← he, Function.comp_apply, k.c.ray_zero, k.polar.Z_v, zero_smul]
    have h1 : (1:ℝ) ∈ Ioc 0 1 := right_mem_Ioc.mpr zero_lt_one
    have hsat := (k.polar.saturated isPreconnected_Ioc Ioc_subset_Ioi_self
      (fun s hs => k.polar.sub (hr s hs).1)
      (fun s hs => by rw [← (hr s hs).2]; exact k.c.d_ray hp hs)
      h1 ⟨ht', ht.2⟩ (hr _ h1).1).2
    rw [k.c.ray_one hp, one_smul] at hsat
    exact hsat
  have i0 := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  have d1 := (k.polar.dZ (show k.c.ray p 0 ∈ _ by rw [k.c.ray_zero]; exact k.polar.mem)).hasFDerivAt.comp_hasDerivAt
    0 (k.c.d_ray_zero p)
  rw [k.c.ray_zero, k.polar.jetZ, ContinuousLinearEquiv.coe_coe, k.L.apply_symm_apply] at d1
  have d2 : HasDerivAt (fun t : ℝ => t • k.polar.Z p) (k.polar.Z p) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (k.polar.Z p)
  exact (uniqueDiffOn_Icc zero_lt_one _ i0).eq_deriv _
    (d2.hasDerivWithinAt.congr_of_mem eq i0) d1.hasDerivWithinAt

lemma constant_prop {X : Type} [TopologicalSpace X] {K : Set X} (hc : IsPreconnected K)
    (P : X → Prop) (h : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x, P y ↔ P x)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : P x ↔ P y := by
  classical
  have hf : ContinuousOn (fun x => decide (P x)) K := by
    intro x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h x hx] with y hy
    simp only [hy]
  simpa using hc.constant hf hx hy

lemma tip_body : ∀ᶠ p in 𝓝 l.v, p ∈ k.body ↔ k.c.Z p ∈ cone := by
  filter_upwards [k.leg.cone_Z k.polar k.axes, k.tip_iff, k.Z_tip] with p h h' he
  rw [h', h, he]

lemma signs (hp : p ∈ k.c.B) :
    (0 ≤ l.Ω p ↔ bil (eta 4) (k.c.Z p) (k.c.Z p) ≤ 0) ∧
    (l.Ω p ≤ 0 ↔ 0 ≤ bil (eta 4) (k.c.Z p) (k.c.Z p)) := by
  let d := bil (eta 4) (k.c.Z p) (k.c.Z p)
  let P t := (0 ≤ l.Ω (k.c.ray p t) ↔ d ≤ 0) ∧
    (l.Ω (k.c.ray p t) ≤ 0 ↔ 0 ≤ d)
  by_cases hn : p = l.v
  · subst p; simp [k.c.Z_v, show l.Ω l.v = 0 from k.leg.vertex.2, bil]
  have loc t (ht : t ∈ Ioc (0:ℝ) 1) : ∀ᶠ s in 𝓝[Ioc (0:ℝ) 1] t, P s ↔ P t := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have ho := k.c.sub (k.c.ray_mem hp (Ioc_subset_Icc_self ht))
    have hr := k.c.track_ray hp ht
    have hc := (k.ok ho).reg.cd.continuousAt.comp hr.cont
    rcases lt_trichotomy (l.Ω (k.c.ray p t)) 0 with h|h|h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with s hs
      change l.Ω (k.c.ray p s) < 0 at hs
      simp [P, h.le, h.not_ge, hs.le, hs.not_ge]
    · filter_upwards [k.zero_track hr ho (k.c.ray_ne hp hn ht) h] with s hs
      simp [P, h, hs]
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with s hs
      change 0 < l.Ω (k.c.ray p s) at hs
      simp [P, h.le, h.not_ge, hs.le, hs.not_ge]
  have hv : Tendsto (k.c.ray p) (𝓝[>] 0) (𝓝 l.v) :=
    ((k.c.ray_zero p) ▸ (k.c.d_ray_zero p).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, hb, he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (hv.eventually ((k.polar.isOpen.eventually_mem k.polar.mem).and k.Z_tip))).exists
  obtain ⟨a, ha, eq⟩ := k.leg.Ω_Z k.polar k.axes hb
  rw [he, k.c.Z_ray hp (Ioc_subset_Icc_self ht), bil_smul_left, bil_smul_right,
    ← mul_assoc, ← mul_assoc] at eq
  suffices P 1 by simpa only [P, d, k.c.ray_one hp] using this
  apply (constant_prop isPreconnected_Ioc P loc ht (right_mem_Ioc.mpr zero_lt_one)).mp
  have hneg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha ht.1) ht.1
  unfold P d
  rw [eq, mul_nonpos_iff, mul_nonneg_iff]
  simp [hneg.le, hneg.not_ge]

/-! ### Straight cone and domain -/

def domain := k.c.Z '' k.body

lemma okY (hz : z ∈ k.c.U) : k.OK (k.c.Y z) := k.ok (k.c.sub (k.c.to_Y hz))

lemma time_lt (hz : z ∈ k.c.U) : z 0 < topTime := k.time_Y hz ▸ (k.okY hz).lt

lemma signs_Y (hz : z ∈ k.c.U) (ht : 0 ≤ z 0) :
    (0 ≤ l.Ω (k.c.Y z) ↔ rad (sp z) ≤ z 0) ∧
    (l.Ω (k.c.Y z) ≤ 0 ↔ z 0 ≤ rad (sp z)) := by
  have h := k.signs (k.c.to_Y hz)
  rwa [k.c.ZY hz, bil_eta (m:=3), ← rad_sq, ← sq, neg_add_nonpos_iff,
    add_comm (- _), ← sub_eq_add_neg, sub_nonneg, sq_le_sq₀ (rad_nonneg _) ht, sq_le_sq₀ ht (rad_nonneg _)] at h

lemma scri_iff (hz : z ∈ k.c.U) (ht : 0 ≤ z 0) :
    z ∈ scri ↔ l.Ω (k.c.Y z) = 0 := by
  rw [scri, mem_ofPred_eq, and_iff_left (k.time_lt hz), le_antisymm_iff, le_antisymm_iff
    (a := l.Ω _), (k.signs_Y hz ht).1, (k.signs_Y hz ht).2, and_comm]

lemma scri_time (h : z ∈ scri) : 0 ≤ z 0 := h.1 ▸ rad_nonneg _

lemma zero (hz : z ∈ k.c.U) (h : z ∈ scri) : l.Ω (k.c.Y z) = 0 :=
  (k.scri_iff hz (scri_time h)).mp h

lemma positive (hz : z ∈ k.c.U) (h : z ∈ inside) : 0 < l.Ω (k.c.Y z) := by
  rw [← not_le, (k.signs_Y hz ((rad_nonneg _).trans h.1.le)).2]
  exact h.1.not_ge

lemma zero_domain : (0 : V 4) ∈ k.domain :=
  ⟨_, .inl k.leg.vertex.1, k.c.Z_v⟩

section
variable [Static.API]

lemma sub : k.domain ⊆ k.c.U := by
  rintro _ ⟨p, hp, rfl⟩
  exact k.c.to_Z (k.basin hp)

lemma body_Y (hz : z ∈ k.domain) : k.c.Y z ∈ k.body := by
  obtain ⟨p, hp, rfl⟩ := hz
  rwa [k.c.YZ (k.basin hp)]

lemma mem_domain (hz : z ∈ k.c.U) : z ∈ k.domain ↔ k.c.Y z ∈ k.body :=
  ⟨k.body_Y, fun h => ⟨_, h, k.c.ZY hz⟩⟩

omit [Static.API] in
lemma Y_ne (hz : z ∈ k.c.U) (hn : z ≠ 0) : k.c.Y z ≠ l.v :=
  fun e => hn (by rw [← k.c.ZY hz, e, k.c.Z_v])

lemma time_pos (hz : z ∈ k.domain) (hn : z ≠ 0) : 0 < z 0 :=
  k.time_Y (k.sub hz) ▸ k.t_body (k.body_Y hz) (k.Y_ne (k.sub hz) hn)

lemma upper : k.domain ⊆ cone := by
  intro z hz
  have ht : 0 ≤ z 0 := by
    by_cases hn : z = 0
    · rw [hn]; exact le_refl _
    · exact (k.time_pos hz hn).le
  exact (k.signs_Y (k.sub hz) ht).1.mp (k.Ω_body (k.body_Y hz))

lemma shape (hz : z ∈ k.domain) :
    ∀ᶠ v in 𝓝 z, v ∈ k.domain ↔ v ∈ cone ∧ -k.wall ≤ k.F (k.c.Y v) := by
  have hu := k.sub hz
  have he := (k.c.dY hu).continuousAt
  by_cases hn : z = 0
  · subst z
    rw [ContinuousAt, k.c.Y_zero] at he
    have h := (neg_neg_of_pos k.wall_pos).trans (k.F_face k.leg.vertex)
    filter_upwards [k.c.open_U.mem_nhds hu, he.eventually k.tip_body,
      (k.cd_F.continuous.continuousAt.tendsto.comp he).eventually (le_mem_nhds h)]
      with v hv h hf
    change -k.wall ≤ k.F (k.c.Y v) at hf
    rw [k.mem_domain hv, h, k.c.ZY hv, and_iff_left hf]
  filter_upwards [k.c.open_U.mem_nhds hu,
    (continuous_apply 0).continuousAt.eventually (le_mem_nhds (k.time_pos hz hn)),
    he.eventually (k.local_iff (k.body_Y hz) (k.Y_ne hu hn))] with v hv ht h
  rw [k.mem_domain hv, h, (k.signs_Y hv ht).1]; rfl

lemma domain_compact (ht : t < topTime) : IsCompact (k.domain ∩ {z | z 0 ≤ t}) := by
  have hc := (k.compact ht).image_of_continuousOn
    (fun p hp => (k.c.dZ (k.basin hp.1)).continuousAt.continuousWithinAt)
  convert! hc using 1
  apply Subset.antisymm
  · rintro _ ⟨⟨p, hp, rfl⟩, hz⟩
    exact ⟨_, ⟨hp, (k.time (k.basin hp)).trans_le hz⟩, rfl⟩
  · rintro _ ⟨p, ⟨hp, ht⟩, rfl⟩
    exact ⟨⟨_, hp, rfl⟩, (k.time (k.basin hp)).symm.trans_le ht⟩

lemma star (hz : z ∈ k.domain) (ht : t ∈ Icc 0 1) : t • z ∈ k.domain := by
  obtain ⟨p, hp, rfl⟩ := hz
  have hb := k.basin hp
  exact ⟨_, k.c.backward k.body_closed k.backward hb hp ht, k.c.Z_ray hb ht⟩

lemma scri_face (hz : z ∈ k.domain) (h : z ∈ scri) : k.c.Y z ∈ l.face :=
  k.Ω_face (k.body_Y hz) (k.zero (k.sub hz) h)

lemma lower : scri ⊆ k.domain := by
  intro z hz
  let f (t : ℝ) := t • z
  have cf : Continuous f := continuous_id.smul continuous_const
  have le t (ht : t ∈ Icc (0:ℝ) 1) : f t 0 ≤ z 0 :=
    mul_le_of_le_one_left (scri_time hz) ht.2
  have ray t (ht : t ∈ Icc (0:ℝ) 1) : f t ∈ scri := by
    refine ⟨?_, (le t ht).trans_lt hz.2⟩
    rw [show f t = t • z from rfl, sp_smul, rad_smul, abs_of_nonneg ht.1, hz.1]; rfl
  have loc t (ht : t ∈ Icc (0:ℝ) 1) : ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t,
      f s ∈ k.domain ↔ f t ∈ k.domain := by
    have e := cf.continuousAt (x := t) |>.tendsto |>.mono_left
      (nhdsWithin_le_nhds (s := Icc 0 1))
    by_cases hm : f t ∈ k.domain
    · have h := (neg_neg_of_pos k.wall_pos).trans (k.F_face (k.scri_face hm (ray t ht)))
      have d := (k.cd_F.continuous.continuousAt.comp
        (k.c.dY (k.sub hm)).continuousAt).tendsto.comp e
      filter_upwards [e.eventually (k.shape hm), d.eventually (le_mem_nhds h),
        self_mem_nhdsWithin] with s hs hf hst
      exact iff_of_true (hs.mpr ⟨(ray _ hst).1.le, hf⟩) hm
    filter_upwards [e ((k.domain_compact hz.2).isClosed.isOpen_compl.mem_nhds
      (show _ ∈ _ from fun h => hm h.1)), self_mem_nhdsWithin] with s h hs
    exact iff_of_false (fun h' => h ⟨h', le s hs⟩) hm
  have hi := constant_prop isPreconnected_Icc (fun t => f t ∈ k.domain)
    loc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [f, k.zero_domain] using hi

end

/-! ### End buffer -/

structure Landing (y : V 4) : Prop where
  late_leg : l.Late y
  pos : 0 < late y
  inO : l.toLeg y ∈ k.O
  t : k.t (l.toLeg y) = late y
  F : k.F (l.toLeg y) = -ratioY y
  W : k.W (l.toLeg y) = l.endW y
  a : k.a (l.toLeg y) = l.endFactor (l.toLeg y)
  b : k.b (l.toLeg y) * jacmat l.toLeg y = sliceCoframe (G l.m y)
  sliced : Sliced (G l.m y)

lemma landing [Static.API] : ∀ᶠ y in tail, k.Landing y := by
  filter_upwards [k.leg.late, tail_late.eventually (lt_mem_nhds
      (show 0 < topTime by unfold topTime; rarith)),
    end_iff.mp k.O_end, k.t_end, k.F_end, k.field.tail, end_iff.mp k.dress.tail_a,
    k.dress.tail_b, tail_temporal k.leg.mass]
    with y hl hp ho ht hf hw ha hb h
  exact ⟨hl, hp, ho, ht, hf, hw, ha, hb, h.sliced⟩

lemma Landing.body_iff [Static.API] {k : Weave l} (h : k.Landing y) :
    l.toLeg y ∈ k.body ↔ y ∈ zone k.wall := by
  rw [mem_zone_iff_ratioY h.late_leg.angle.ne]
  rw [body, mem_union, mem_preimage]
  rw [h.late_leg.K_iff, h.F]
  constructor
  · rintro (h|h)
    · exact ⟨h.1, h.2.trans k.wall_pos.le⟩
    · exact ⟨by rarith [h.2], by rarith [h.1]⟩
  · rintro ⟨h1, h2⟩
    rcases le_total (ratioY y) 0 with h|h
    · exact .inl ⟨h1, h⟩
    · exact .inr ⟨by rarith [h2], by rarith [h]⟩

lemma seam_margin [Static.API] {d} (hd : 0 < d)
    (h : ∀ y, Band y → gap y = d → k.Landing y) :
    ∃ b > 0, ∀ y, Band y → gap y = d →
      ratioY y ∈ Icc (-1-b) (k.wall + b) → l.toLeg y ∈ k.c.B := by
  have hc := compact_angle hd d
  have hr : ContinuousOn ratioY {y | Angle y ∧ gap y ∈ Icc d d} :=
    fun _ hy => (contDiffAt_ratioY (k:=∞) hy.1.ne).continuousAt.continuousWithinAt
  obtain ⟨b, hb, hb'⟩ := widen_compact (P := fun y => l.toLeg y ∈ k.c.B) hc
    ((continuousOn_const (c := -1) |>.sub hr).sup (hr.sub (continuousOn_const (c := k.wall))))
    (by
      rintro y ⟨a, he⟩ hh
      change max (-1 - ratioY y) (ratioY y - k.wall) ≤ 0 at hh
      obtain ⟨h1, h2⟩ := max_le_iff.mp hh
      have hy := h y (band_of_ratio a.ne ⟨by rarith [h1], by rarith [h2, k.wall_small]⟩)
        (he.2.antisymm he.1)
      exact hy.late_leg.cd.continuousAt (k.c.isOpen.mem_nhds (k.basin
        (hy.body_iff.mpr ((mem_zone_iff_ratioY a.ne).mpr
          ⟨by rarith [h1], by rarith [h2]⟩)))))
  refine ⟨b, hb, fun y hy he hr => hb' y ⟨hy.angle, he.ge, he.le⟩ ?_⟩
  change max (-1 - ratioY y) (ratioY y - k.wall) ≤ b
  exact max_le (by rarith [hr.1]) (by rarith [hr.2])

end Weave

structure Collar (l : Leg) extends Weave l where
  cap : ℝ
  cap_pos : 0 < cap
  small : 2 * cap < topTime
  reaches (p : V 4) : p ∈ toWeave.body → topTime - cap ≤ t p →
    toWeave.Landing (l.toEnd p) ∧ l.toLeg (l.toEnd p) = p
  lands (y : V 4) : Band y → gap y ≤ 2 * cap → toWeave.Landing y
  κ : ℝ
  κ_pos : 0 < κ
  κ_le : κ ≤ cap
  κ_small : 2 * κ ≤ 1/2000
  seam (y : V 4) : Band y → gap y = cap →
    ratioY y ∈ Icc (-1 - κ) (wall + κ + κ) → l.toLeg y ∈ c.B

theorem Good.collar [Static.API] [CurvatureAPI] (hl : l.Good ∞) : Nonempty (Collar l) := by
  obtain ⟨k, -⟩ := hl.weave (P := fun _ => True) (Eventually.of_forall fun _ => trivial) 0
  obtain ⟨a, ha, h⟩ := k.near_top ((hl.end_to.eventually k.landing).and
    (hl.end_late.mono fun _ => And.right))
  obtain ⟨b, hb, hb'⟩ := eventually_tail.mp k.landing
  obtain ⟨d, hd, hmin⟩ := exists_between (lt_min ha (lt_min (half_pos hb)
    (show 0 < topTime/2 by unfold topTime; rarith)))
  obtain ⟨h1, h2, h3⟩ := (show d < a ∧ d < b/2 ∧ d < topTime/2 by simpa using hmin)
  obtain ⟨e, he, he'⟩ := k.seam_margin hd (fun y hy he => hb' y hy (by rarith [he, h2, hd]))
  obtain ⟨κ, hκ, hκ'⟩ := exists_between (lt_min hd (lt_min (half_pos he)
    (show (0:ℝ) < 1/4000 by rarith)))
  obtain ⟨h4, h5, h6⟩ := (show κ < d ∧ κ < e/2 ∧ κ < 1/4000 by simpa using hκ')
  exact ⟨⟨k, d, hd, by rarith [h3], fun p hp ht => h p hp (by rarith [ht, h1]),
    fun y hy hg => hb' y hy (by rarith [hg, h2]), κ, hκ, h4.le, by rarith [h6],
    fun y hy he hr => he' y hy he ⟨by rarith [hr.1, h5, hκ], by rarith [hr.2, h5]⟩⟩⟩

/-! ### Rig fields -/

def retTime (m R : ℝ) := Static.ret m (R⁻¹ • (Pi.single 0 1 : V 3))

def flatConn : Cartan.Conn :=
  Cartan.canon (fun _ => eta 4) (fun _ => 1)

namespace Collar
variable (k : Collar l)

def seamTime := topTime - k.cap

def seamY (n : V 3) : V 4 :=
  let x := (k.cap / 1.4) • n
  tx (0.4 * rad x - k.cap) x

def argY (y : V 4) := (1.4 / gap y) • sp y

def gZ := pullback k.c.Y k.conf
def bZ (z : V 4) := k.b (k.c.Y z) * jacmat k.c.Y z
def omegaZ := k.toSkeleton.omega ∘ k.c.Y

def rig : Rig where
  K := k.domain
  S := k.c.U
  A0 := Cartan.canon k.gZ k.bZ
  I0 := Cartan.canonI k.gZ k.bZ k.omegaZ
  F := k.F ∘ k.c.Y
  σ := k.c.Z ∘ l.base ∘ Function.invFun l.σ
  wall := k.wall
  a := k.wall + k.κ
  cap := k.cap
  κ := k.κ
  ψ n := (k.seamTime)⁻¹ • sp (k.c.Z (l.toLeg (k.seamY n)))
  flat := flatConn 0
  h := retTime l.m

/-! ### End transition and domain properties -/

lemma cap_lt : k.cap < topTime := by rarith [k.small, k.cap_pos]

lemma seamTime_pos : 0 < k.seamTime := sub_pos.mpr k.cap_lt

lemma wall_lt : k.wall < k.rig.a :=
  lt_add_of_pos_right _ k.κ_pos

lemma a_small : k.rig.a + k.κ ≤ 1/1000 := by
  change k.wall + k.κ + k.κ ≤ _
  rarith [k.κ_small, k.wall_small]

lemma margin : k.rig.a + k.κ < 0.1 ∧ k.cap + k.κ < topTime :=
  ⟨by darith [k.a_small], by rarith [k.κ_le, k.small]⟩

lemma a_lt : k.rig.a < 0.1 := by darith [k.margin.1, k.κ_pos]

lemma zone_iff : y ∈ k.rig.zonePlus ↔
    sp y ≠ 0 ∧ ratioY y ∈ Ioo (-1-k.κ) (k.rig.a+k.κ) := by
  rw [Rig.zonePlus, mem_ofPred_eq, rad_pos_iff]
  refine and_congr_right fun h => ?_
  have hp := rad_pos_iff.mpr h
  rw [mem_Ioo, ratioY, lt_div_iff₀ hp, div_lt_iff₀ hp, neg_add']
  rfl

lemma zone_band (hy : y ∈ k.rig.zonePlus) : Band y := by
  obtain ⟨h, lo, hi⟩ := k.zone_iff.mp hy
  exact band_of_ratio h ⟨by rarith [lo, k.κ_small], hi.le.trans k.a_small⟩

lemma buffer_of_sector (hy : y ∈ sector k.wall k.cap) : y ∈ k.rig.buffer := by
  refine ⟨k.zone_iff.mpr ?_, hy.2.trans_lt (lt_add_of_pos_right _ k.κ_pos)⟩
  have hn := rad_pos_iff.mp hy.1.1
  obtain ⟨lo, hi⟩ := (mem_zone_iff_ratioY hn).mp hy.1
  exact ⟨hn, by rarith [lo, k.κ_pos], by rarith [hi, k.wall_lt, k.κ_pos]⟩

lemma gap_le (hy : y ∈ k.rig.buffer) : gap y ≤ 2 * k.cap :=
  (show gap y < k.cap + k.κ from hy.2).le.trans (by rarith [k.κ_le])

lemma land (hy : y ∈ k.rig.buffer) : k.Landing y :=
  k.lands y (k.zone_band hy.1) (k.gap_le hy)

lemma gap_seam (n) : gap (k.seamY n) = k.cap := by
  simp [gap, seamY]

lemma sp_seam (n) : sp (k.seamY n) = (k.cap / 1.4) • n := sp_tx ..

lemma argY_seam (n) : argY (k.seamY n) = n := by
  rw [argY, k.gap_seam, k.sp_seam, smul_smul]
  have e : 1.4 / k.cap * (k.cap / 1.4) = 1 := by field_simp [k.cap_pos.ne']
  rw [e, one_smul]

lemma seam_eq (hg : 0 < gap y) :
    k.seamY (argY y) = (k.cap / gap y) • y := by
  have h := div_pos k.cap_pos hg
  simp only [seamY, argY]
  have e : (k.cap / 1.4) * (1.4 / gap y) = k.cap / gap y := by ring
  rw [smul_smul, e, rad_smul, abs_of_pos h]
  have e' : 0.4 * (k.cap / gap y * rad (sp y)) - k.cap = k.cap / gap y * y 0 := by
    rw [show y 0 = 0.4 * rad (sp y) - gap y from (sub_sub_cancel ..).symm,
      mul_sub, div_mul_cancel₀ _ hg.ne']
    rarith
  rw [e', tx_smul, tx_sp]

lemma ψ_eq (n) : k.rig.ψ n =
    (k.seamTime)⁻¹ • sp (k.c.Z (l.toLeg (k.seamY n))) := rfl

lemma YZ_formula (y) :
    k.rig.YZ y = tx (late y) (late y • k.rig.ψ (argY y)) := rfl

variable [Static.API]

lemma transition (hy : y ∈ k.rig.buffer) :
    l.toLeg y ∈ k.c.B ∧ k.c.Z (l.toLeg y) = k.rig.YZ y := by
  have bd := k.zone_band hy.1
  have hg := bd.angle.gap_pos
  let I := Ico (topTime - 2*k.cap) topTime
  let c t := (topTime - t)/gap y
  let f t := c t • y
  have pos : I ⊆ Ioi 0 := fun _ ht => (sub_pos.mpr k.small).trans_le ht.1
  have it : late y ∈ I :=
    ⟨sub_le_sub_left (k.gap_le hy) _, sub_lt_self _ hg⟩
  have is : k.seamTime ∈ I :=
    ⟨sub_le_sub_left (by rarith [k.cap_pos]) _, sub_lt_self _ k.cap_pos⟩
  have cp {t} (ht : t ∈ I) : 0 < c t := div_pos (sub_pos.mpr ht.2) hg
  have g {t} (ht : t ∈ I) : gap (f t) = topTime - t :=
    (gap_smul (cp ht).le y).trans (div_mul_cancel₀ _ hg.ne')
  have land {t} (ht : t ∈ I) : k.Landing (f t) :=
    k.lands _ (bd.smul (cp ht)) (by rw [g ht]; rarith [ht.1])
  have der t (ht : t ∈ I) :
      HasDerivAt (l.toLeg ∘ f) (t⁻¹ • k.W (l.toLeg (f t))) t := by
    have dc : HasDerivAt c (-1/gap y) t :=
      ((hasDerivAt_id' t).const_sub _).div_const _
    apply ((land ht).late_leg.diff.hasFDerivAt.comp_hasDerivAt t
      (dc.smul_const y)).congr_deriv
    rw [(land ht).W, endW, late, g ht, sub_sub_cancel, map_smul]
    have e : fderiv ℝ l.toLeg (f t) (f t) =
        c t • fderiv ℝ l.toLeg (f t) y := map_smul _ _ _
    rw [e, smul_smul, smul_smul]
    congr 1
    have ht0 : 0 < t := pos ht
    unfold c; field_simp [(sub_pos.mpr ht.2).ne']
  have bs : l.toLeg (f k.seamTime) ∈ k.c.B := by
    refine k.seam _ (bd.smul (cp is)) ((g is).trans (sub_sub_cancel ..)) ?_
    have hr := (k.zone_iff.mp hy.1).2
    unfold f
    rw [ratioY_smul (cp is)]
    exact ⟨hr.1.le, hr.2.le⟩
  obtain ⟨hb, e⟩ := k.c.saturated isPreconnected_Ico pos (γ := l.toLeg ∘ f)
    (fun _ ht => (land ht).inO) der is it bs
  have ft : f (late y) = y := by
    simp only [f, c, late, sub_sub_cancel, div_self hg.ne', one_smul]
  have fs : f k.seamTime = k.seamY (argY y) := by
    simp only [f, c, seamTime, sub_sub_cancel, k.seam_eq hg]
  rw [Function.comp_apply, ft] at hb e
  rw [Function.comp_apply, fs] at e
  have e' := congrArg sp e
  rw [sp_smul, sp_smul] at e'
  refine ⟨hb, ?_⟩
  rw [← tx_sp (k.c.Z (l.toLeg y)), ← k.time hb, (k.land hy).t, k.YZ_formula, k.ψ_eq,
    smul_comm (late y), ← e', inv_smul_smul₀ k.seamTime_pos.ne']

def backZ := l.toEnd ∘ k.c.Y

lemma lands_Z (hy : y ∈ k.rig.buffer) : k.rig.YZ y ∈ k.c.U :=
  (k.transition hy).2 ▸ k.c.to_Z (k.transition hy).1

lemma inv_YZ (hy : y ∈ k.rig.buffer) : k.c.Y (k.rig.YZ y) = l.toLeg y := by
  rw [← (k.transition hy).2, k.c.YZ (k.transition hy).1]

lemma back_YZ (hy : y ∈ k.rig.buffer) : k.backZ (k.rig.YZ y) = y := by
  rw [backZ, Function.comp_apply, k.inv_YZ hy, (k.land hy).late_leg.inv]

lemma inj_YZ : InjOn k.rig.YZ k.rig.buffer :=
  LeftInvOn.injOn (show LeftInvOn k.backZ k.rig.YZ _ from fun _ => k.back_YZ)

lemma cd_back (hy : y ∈ k.rig.buffer) : ContDiffAt ℝ ∞ k.backZ (k.rig.YZ y) := by
  refine ContDiffAt.comp _ ?_ (k.c.cdY (k.lands_Z hy))
  rw [k.inv_YZ hy]; exact (k.land hy).late_leg.cd_inv

lemma germ_YZ (hy : y ∈ k.rig.buffer) : k.rig.YZ =ᶠ[𝓝 y] k.c.Z ∘ l.toLeg := by
  filter_upwards [k.rig.isOpen_buffer.mem_nhds hy] with x hx using (k.transition hx).2.symm

lemma cd_YZ (hy : y ∈ k.rig.buffer) : ContDiffAt ℝ ∞ k.rig.YZ y :=
  ((k.c.cdZ (k.transition hy).1).comp _ (k.land hy).late_leg.cd).congr_of_eventuallyEq
    (k.germ_YZ hy)

lemma det_YZ (hy : y ∈ k.rig.buffer) : (jacmat k.rig.YZ y).det ≠ 0 :=
  (det_of_local_leftInv ((k.cd_YZ hy).differentiableAt (by decide))
    ((k.cd_back hy).differentiableAt (by decide)) (by
      filter_upwards [k.rig.isOpen_buffer.mem_nhds hy] with x hx using k.back_YZ hx)).1

lemma cone_YZ (hy : y ∈ k.rig.buffer) : k.rig.YZ y ∈ cone ↔ -rad (sp y) ≤ y 0 := by
  have h := k.land hy
  rw [cone, mem_ofPred_eq, ← (k.signs_Y (k.lands_Z hy) h.pos.le).1,
    k.inv_YZ hy, h.late_leg.Ω_nonneg, Vv]
  exact neg_le_iff_add_nonneg'.symm

lemma scri_YZ (hy : y ∈ k.rig.buffer) : k.rig.YZ y ∈ scri ↔ -rad (sp y) = y 0 := by
  have h := k.land hy
  rw [k.scri_iff (k.lands_Z hy) h.pos.le, k.inv_YZ hy, h.late_leg.Ω_zero, Vv]
  exact neg_eq_iff_add_eq_zero.symm

lemma F_YZ (hy : y ∈ k.rig.buffer) : k.rig.F (k.rig.YZ y) = -y 0 / rad (sp y) := by
  change k.F (k.c.Y _) = _
  rw [k.inv_YZ hy, (k.land hy).F, ratioY, neg_div]

lemma domain_YZ (hy : y ∈ k.rig.buffer) :
    k.rig.YZ y ∈ k.domain ↔ y ∈ zone k.wall := by
  rw [k.mem_domain (k.lands_Z hy), k.inv_YZ hy, (k.land hy).body_iff]

lemma reaches_Z (hp : p ∈ k.body) (ht : k.seamTime ≤ k.t p) :
    l.toEnd p ∈ sector k.wall k.cap ∧ k.c.Z p = k.rig.YZ (l.toEnd p) := by
  obtain ⟨h, e⟩ := k.reaches p hp ht
  have ht' := h.t
  rw [e, late] at ht'
  have hy : l.toEnd p ∈ sector k.wall k.cap :=
    ⟨h.body_iff.mp (by rwa [e]), by rw [mem_ofPred_eq]; unfold seamTime at ht; rarith [ht, ht']⟩
  exact ⟨hy, by rw [← (k.transition (k.buffer_of_sector hy)).2, e]⟩

lemma domain_tail :
    k.domain ∩ {z | k.seamTime ≤ z 0} = k.rig.YZ '' sector k.wall k.cap := by
  apply Subset.antisymm
  · rintro _ ⟨⟨p, hp, rfl⟩, ht⟩
    obtain ⟨hy, e⟩ := k.reaches_Z hp (by rw [k.time (k.basin hp)]; exact ht)
    exact ⟨_, hy, e.symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(k.domain_YZ (k.buffer_of_sector hy)).mpr hy.1, sub_le_sub_left (show gap y ≤ k.cap from hy.2) topTime⟩

lemma σ_tail : ∃ R, ∀ x, R < rad x →
    k.rig.σ x = k.rig.YZ (tx 0 ((2 / rad x ^ 2) • x)) := by
  obtain ⟨r, hr, h⟩ := k.body_end (k.t_top.eventually (le_mem_nhds
    (show k.seamTime < topTime from sub_lt_self _ k.cap_pos)))
  refine ⟨r, fun x hx => ?_⟩
  have e := Function.leftInverse_invFun k.leg.σ_bij.1 x
  rw [k.leg.σ_tail x (hr.trans hx)] at e
  have hp : l.base x ∈ k.body := .inl (k.leg.base_mem _)
  have ht := h _ hp (by rw [sp_base]; exact hx)
  change k.c.Z (l.base (Function.invFun _ x)) = _
  rw [e, (k.reaches_Z hp ht).2, k.leg.base_toEnd (hr.trans hx)]

end Collar

/-! ### Celestial sphere -/

namespace Collar
variable (k : Collar l) {n : V 3}

def mark (n : V 3) : V 4 := tx k.seamTime (k.seamTime • n)

def unmark (z : V 4) : V 3 := k.seamTime⁻¹ • sp z

lemma unmark_mark (n : V 3) : k.unmark (k.mark n) = n := by
  rw [unmark, mark, sp_tx, inv_smul_smul₀ k.seamTime_pos.ne']

lemma cd_mark : ContDiff ℝ ∞ k.mark :=
  contDiff_const.tx (contDiff_const.fun_smul contDiff_id)

lemma cd_unmark : ContDiff ℝ ∞ k.unmark := contDiff_const.fun_smul contDiff_sp

lemma mark_scri : k.mark n ∈ scri ↔ n ∈ News.sky := by
  rw [scri, mark, mem_ofPred_eq, tx_zero,
    and_iff_left (show k.seamTime < topTime from sub_lt_self _ k.cap_pos),
    sp_tx, rad_smul, abs_of_pos k.seamTime_pos]
  exact mul_eq_left₀ k.seamTime_pos.ne'

lemma YZ_seam (n : V 3) : k.rig.YZ (k.seamY n) = k.mark (k.rig.ψ n) := by
  rw [k.YZ_formula, k.argY_seam, late, k.gap_seam]
  rfl

lemma cone_seam :
    -rad (sp (k.seamY n)) = k.seamY n 0 ↔ n ∈ News.sky := by
  have hp : 0 < k.cap / 1.4 := div_pos k.cap_pos (by darith)
  simp only [seamY, sp_tx, tx_zero, rad_smul, abs_of_pos hp, News.sky, mem_ofPred_eq]
  constructor
  · intro h
    apply mul_left_cancel₀ k.cap_pos.ne'
    darith [h]
  · intro h; rw [h]; darith

lemma cd_seam (hn : n ∈ News.sky) : ContDiffAt ℝ ∞ k.seamY n := by
  have hp : 0 < k.cap / 1.4 := div_pos k.cap_pos (by darith)
  have hne : n ≠ 0 := rad_pos_iff.mp (by rw [show rad n = 1 from hn]; exact zero_lt_one)
  have hx : ContDiffAt ℝ ∞ (fun n : V 3 => (k.cap / 1.4) • n) n :=
    contDiffAt_const.fun_smul contDiffAt_id
  exact ((contDiffAt_const.mul ((contDiffAt_rad
    (smul_ne_zero hp.ne' hne)).comp _ hx)).sub contDiffAt_const).tx hx

lemma seam_buffer (hn : n ∈ News.sky) : k.seamY n ∈ k.rig.buffer := by
  refine k.buffer_of_sector ⟨?_, (k.gap_seam n).le⟩
  have h := k.cone_seam.mpr hn
  apply mem_zone_of_gap_pos (by rw [k.gap_seam]; exact k.cap_pos) h.le
  rw [← h]
  exact (neg_nonpos.mpr (rad_nonneg _)).trans (mul_nonneg k.wall_pos.le (rad_nonneg _))

def unψ := argY ∘ k.backZ ∘ k.mark

variable [Static.API]

lemma ψ_sky (hn : n ∈ News.sky) : k.rig.ψ n ∈ News.sky := by
  rw [← k.mark_scri, ← k.YZ_seam, k.scri_YZ (k.seam_buffer hn), k.cone_seam]
  exact hn

lemma cd_ψ (hn : n ∈ News.sky) : ContDiffAt ℝ ∞ k.rig.ψ n := by
  have e : k.rig.ψ = k.unmark ∘ k.rig.YZ ∘ k.seamY := by
    funext n; rw [Function.comp_apply, Function.comp_apply, k.YZ_seam, k.unmark_mark]
  rw [e]
  exact k.cd_unmark.contDiffAt.comp _ ((k.cd_YZ (k.seam_buffer hn)).comp _ (k.cd_seam hn))

lemma surj_ψ (hn : n ∈ News.sky) : ∃ x ∈ News.sky, k.rig.ψ x = n := by
  have hs := k.mark_scri.mpr hn
  obtain ⟨y, hy, e⟩ := Set.ext_iff.mp k.domain_tail (k.mark n) |>.mp ⟨k.lower hs, le_refl k.seamTime⟩
  have hg : gap y = k.cap := by
    have ht : topTime - gap y = topTime - k.cap := congrFun e 0
    rarith [ht]
  have h : k.seamY (argY y) = y := by
    rw [k.seam_eq (hg.symm ▸ k.cap_pos), hg, div_self k.cap_pos.ne', one_smul]
  refine ⟨argY y, ?_, ?_⟩
  · rwa [← k.cone_seam, h, ← k.scri_YZ (k.buffer_of_sector hy), e]
  · rw [← k.unmark_mark (k.rig.ψ _), ← k.YZ_seam, h, e, k.unmark_mark]

lemma left_ψ (hn : n ∈ News.sky) : k.unψ ∘ k.rig.ψ =ᶠ[𝓝 n] id := by
  filter_upwards [(k.cd_seam hn).continuousAt
    (k.rig.isOpen_buffer.mem_nhds (k.seam_buffer hn))] with x hx
  change argY (k.backZ (k.mark (k.rig.ψ x))) = x
  rw [← k.YZ_seam, k.back_YZ hx, k.argY_seam]

lemma unψ_smooth (hn : n ∈ News.sky) : ContDiffAt ℝ ∞ k.unψ n := by
  obtain ⟨x, hx, rfl⟩ := k.surj_ψ hn
  refine ContDiffAt.comp _ ?_ (ContDiffAt.comp _ ?_ k.cd_mark.contDiffAt)
  · rw [Function.comp_apply, ← k.YZ_seam, k.back_YZ (k.seam_buffer hx)]
    have h := (k.land (k.seam_buffer hx)).late_leg.angle
    exact (contDiffAt_const.div (contDiffAt_gap h.ne) h.gap_pos.ne').fun_smul contDiff_sp.contDiffAt
  · rw [← k.YZ_seam]
    exact k.cd_back (k.seam_buffer hx)

lemma sky : News.SkyDiffeo k.rig.ψ := by
  refine ⟨fun _ => k.ψ_sky, fun _ => k.cd_ψ, k.unψ,
    fun n hn => ?_, fun _ => k.unψ_smooth,
    fun _ hx => (k.left_ψ hx).eq_of_nhds, fun n hn => ?_⟩ <;>
    obtain ⟨x, hx, rfl⟩ := k.surj_ψ hn <;>
    rw [show k.unψ (k.rig.ψ x) = x from (k.left_ψ hx).eq_of_nhds]
  exact hx

lemma det_ψ (hn : n ∈ News.sky) : (jacmat k.rig.ψ n).det ≠ 0 :=
  (det_of_local_leftInv ((k.cd_ψ hn).differentiableAt (by decide))
    ((k.unψ_smooth (k.ψ_sky hn)).differentiableAt (by decide)) (k.left_ψ hn)).1

end Collar

/-! ### Lift in the domain -/

lemma framed_pull {g b : V 4 → Mat 4 4} {f : V 4 → V 4}
    (hb : Cartan.Framed g b ∞ (f p)) (hc : ContDiffAt ℝ ∞ f p)
    (hd : (jacmat f p).det ≠ 0) :
    Cartan.Framed (pullback f g) (fun x => b (f x) * jacmat f x) ∞ p where
  cd := (hb.cd.comp _ hc).matrix_mul (hc.jacmat (by decide))
  det := by rw [Matrix.det_mul]; exact mul_ne_zero hb.det hd
  pull := by
    filter_upwards [hc.continuousAt.eventually hb.pull] with x h
    rw [pull_mul, h]; rfl

namespace Collar
open scoped TangentTactic
variable (k : Collar l)

lemma det_Y (hz : z ∈ k.c.U) : (jacmat k.c.Y z).det ≠ 0 :=
  (det_of_local_leftInv (k.c.dY hz) (k.c.dZ (k.c.to_Y hz)) (by
    filter_upwards [k.c.open_U.mem_nhds hz] with v hv using k.c.ZY hv)).1

lemma det_Z (hp : p ∈ k.c.B) : (jacmat k.c.Z p).det ≠ 0 :=
  (det_of_local_leftInv (k.c.dZ hp) (k.c.dY (k.c.to_Z hp)) (by
    filter_upwards [k.c.isOpen.mem_nhds hp] with q hq using k.c.YZ hq)).1

lemma framed (hz : z ∈ k.c.U) : Cartan.Framed k.gZ k.bZ ∞ z :=
  framed_pull (k.okY hz).framed (k.c.cdY hz) (k.det_Y hz)

lemma vacZ [CurvatureAPI] (hz : z ∈ k.c.U) : RegVac k.gZ k.omegaZ z :=
  ((k.okY hz).reg.scale k.dress.cd.contDiffAt (k.dress.pos _).ne').pull
    (k.c.cdY hz) (k.det_Y hz)

lemma g0 (hz : z ∈ k.c.U) : k.rig.g0 z = k.gZ z :=
  (k.framed hz).canon_metric

lemma omega0 : k.rig.Ω0 = k.omegaZ := Cartan.omegaOf_canonI ..

lemma b0 (hz : z ∈ k.c.U) : k.rig.b z = k.bZ z := (k.framed hz).canon_coframe

lemma cd_F_rig (hz : z ∈ k.c.U) : ContDiffAt ℝ ∞ k.rig.F z :=
  k.cd_F.contDiffAt.comp _ (k.c.cdY hz)

lemma slope (hz : z ∈ k.c.U) (hf : k.rig.F z ≤ 0) : fderiv ℝ k.rig.F z z ≤ 0 := by
  change fderiv ℝ (k.F ∘ _) z z ≤ 0
  rw [fderiv_comp z (k.cd_F.differentiable (by decide) _) (k.c.dY hz),
    ContinuousLinearMap.comp_apply, k.c.euler hz]
  exact (k.okY hz).slope hf

lemma g_tip : k.rig.g0 0 = eta 4 := by
  rw [k.g0 k.c.zero_mem, gZ, pullback, k.c.Y_zero, Skeleton.conf, k.dress.tip.eq_of_nhds,
    one_pow, one_smul]
  apply bil_ext
  intro v w
  rw [bil_pull, jacmat_mulVec, jacmat_mulVec, k.c.jetY, ← k.axes.iso,
    ContinuousLinearEquiv.coe_coe, k.L.apply_symm_apply, k.L.apply_symm_apply]

lemma times (hz : z ∈ k.c.U) :
    Sliced (k.rig.g0 z) ∧ (k.rig.F z ≤ 0 →
      (Cone.ofSlice (k.rig.g0 z)).temporal (-grad k.rig.F z)) := by
  obtain ⟨c, hc, hg, ht, hF⟩ := (k.okY hz).times
  let a := k.a (k.c.Y z) ^ 2
  have ha := pow_pos (k.dress.pos (k.c.Y z)) 2
  let b := (c.scale a).pull (jacmat k.c.Y z)
  have hb : b.Good := (hc.scale ha).pull (k.det_Y hz)
  have hbg : b.g = k.rig.g0 z := by
    rw [k.g0 hz, gZ, pullback, Skeleton.conf, ← hg]; rfl
  have hbt : b.temporal (Pi.single 0 1) := by
    have e : (fun q => k.t (k.c.Y q)) =ᶠ[𝓝 z] fun q => q 0 := by
      filter_upwards [k.c.open_U.mem_nhds hz] with q hq using k.time_Y hq
    rw [← grad_proj 0 z, ← grad_congr e,
      grad_comp_transpose ((k.okY hz).cd_t.differentiableAt (by decide)) (k.c.dY hz)]
    exact (Cone.pull_temporal _ (k.det_Y hz)).mpr ((Cone.scale_temporal _ ha).mpr ht)
  rw [← hbg, hb.slice_eq hbt]
  refine ⟨hb.sliced hbt, fun hf => ?_⟩
  change b.temporal (-grad (fun q => k.F (k.c.Y q)) z)
  rw [grad_comp_transpose (k.cd_F.differentiable (by decide) _) (k.c.dY hz),
    ← Matrix.mulVec_neg]
  exact (Cone.pull_temporal _ (k.det_Y hz)).mpr ((Cone.scale_temporal _ ha).mpr (hF hf))

lemma omega0_apply (z : V 4) : k.rig.Ω0 z = k.a (k.c.Y z) * l.Ω (k.c.Y z) :=
  congrFun k.omega0 z

lemma d_omega_zero (hz : z ∈ k.c.U) (h : l.Ω (k.c.Y z) = 0) (v : V 4) :
    fderiv ℝ k.rig.Ω0 z v =
      k.a (k.c.Y z) * fderiv ℝ l.Ω (k.c.Y z) (fderiv ℝ k.c.Y z v) := by
  rw [funext k.omega0_apply]
  tangent_deriv
  · rw [h, mul_zero, zero_add]
  · exact k.c.dY hz
  · exact k.dress.cd.differentiable (by decide) _
  · exact (k.okY hz).reg.cd.differentiableAt (by decide)

lemma zero_scri (hz : z ∈ k.c.U) (h : z ∈ scri) : k.rig.Ω0 z = 0 := by
  rw [k.omega0_apply, k.zero hz h, mul_zero]

lemma positive_inside (hz : z ∈ k.c.U) (h : z ∈ inside) : 0 < k.rig.Ω0 z :=
  (k.omega0_apply z).symm ▸ mul_pos (k.dress.pos _) (k.positive hz h)

lemma d_scri (hz : z ∈ k.c.U) (h : z ∈ scri) (hn : z ≠ 0) :
    fderiv ℝ k.rig.Ω0 z ≠ 0 := by
  intro e
  have h0 := k.zero hz h
  apply (k.okY hz).dΩ h0 (k.Y_ne hz hn)
  ext v
  obtain ⟨w, rfl⟩ := (equivOfDet (k.det_Y hz)).surjective v
  rw [equivOfDet_apply, jacmat_mulVec]
  have eq := k.d_omega_zero hz h0 w
  rw [e, zero_apply] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (k.dress.pos _).ne'

lemma ruled (hz : z ∈ k.c.U) (h : z ∈ scri) : bil (k.rig.g0 z) z z = 0 := by
  rw [k.g0 hz, gZ, pullback, bil_pull, jacmat_mulVec, k.c.euler hz, Skeleton.conf, smul_bil,
    (k.okY hz).ruling (k.zero hz h) _ ((k.okY hz).tangent (k.zero hz h)), mul_zero]

lemma regular_lift [Cartan.GeometryAPI] (hz : z ∈ k.c.U) : Cartan.Regular k.rig.A0 ∞ z :=
  Cartan.GeometryAPI.regular_canon (k.framed hz)

section
variable [CurvatureAPI]

lemma vac [Cartan.GeometryAPI] (hz : z ∈ k.c.U) :
    Cartan.Vac k.rig.A0 k.rig.I0 0 z :=
  Cartan.GeometryAPI.vac_canon ((k.framed hz).of_le (by decide))
    ((k.vacZ hz).cd.of_le (by decide)) (RegVac.ein (by
      filter_upwards [k.c.open_U.mem_nhds hz] with x hx using k.vacZ hx))

lemma cd_I [Cartan.GeometryAPI] (hz : z ∈ k.c.U) :
    ContDiffAt ℝ ∞ k.rig.I0 z :=
  Cartan.GeometryAPI.cd_canonI (k.framed hz) (k.vacZ hz).cd

lemma dense (hz : z ∈ k.c.U) : z ∈ closure {q | k.rig.Ω0 q ≠ 0} := by
  rw [k.omega0]
  exact (k.vacZ hz).dense

lemma I_tip : ∃ c : ℝ, 0 < c ∧ k.rig.I0 0 = c • Cartan.X := by
  have h0 : l.Ω (k.c.Y 0) = 0 := by rw [k.c.Y_zero]; exact k.leg.vertex.2
  have hz := k.c.zero_mem
  have hm := (k.vacZ hz).metric
  refine ⟨_, neg_pos.mpr k.leg.s_neg,
    Cartan.canonI_apex hm.isSymm hm.det_ne ?_ ?_ ?_⟩
  · rw [← k.omega0, k.omega0_apply, h0, mul_zero]
  · intro i
    rw [← k.omega0, pd, k.d_omega_zero hz h0, k.c.Y_zero, k.leg.crit, zero_apply, mul_zero]
  · have h := ((k.okY hz).reg.scale k.dress.cd.contDiffAt (k.dress.pos _).ne')
    change RegVac k.conf k.toSkeleton.omega _ at h
    have eg : k.conf =ᶠ[𝓝 l.v] l.g := by
      filter_upwards [k.dress.tip] with p hp
      rw [Skeleton.conf, hp, one_pow, one_smul]
    have eu : k.toSkeleton.omega =ᶠ[𝓝 l.v] l.Ω := by
      filter_upwards [k.dress.tip] with p hp
      rw [Skeleton.omega, hp, one_mul]
    rw [gZ, omegaZ, (h.metric.of_le (by decide)).hessian_pullback
        ((k.c.cdY hz).of_le (by decide)) (k.det_Y hz) (h.cd.of_le (by decide)),
      pullback, k.c.Y_zero, hessian_congr eg eu, k.leg.hess_tip, eg.eq_of_nhds, smul_pull]

end

section
variable [Static.API]

lemma germ_inv_YZ (hy : y ∈ k.rig.buffer) :
    k.c.Y ∘ k.rig.YZ =ᶠ[𝓝 y] l.toLeg := by
  filter_upwards [k.rig.isOpen_buffer.mem_nhds hy] with x hx using k.inv_YZ hx

lemma jac_inv_YZ (hy : y ∈ k.rig.buffer) :
    jacmat k.c.Y (k.rig.YZ y) * jacmat k.rig.YZ y = jacmat l.toLeg y := by
  rw [← jacmat_comp (k.c.dY (k.lands_Z hy)) ((k.cd_YZ hy).differentiableAt (by decide))]
  exact (k.germ_inv_YZ hy).jacmat_eq

lemma g_YZ (hy : y ∈ k.rig.buffer) :
    pullback k.rig.YZ k.gZ y = G l.m y := by
  have h := k.land hy
  rw [pullback, gZ, pullback, ← pull_mul, k.jac_inv_YZ hy, k.inv_YZ hy,
    Skeleton.conf, h.a, smul_pull, h.late_leg.g_eq]
  rfl

lemma g0_YZ (hy : y ∈ k.rig.buffer) :
    pullback k.rig.YZ k.rig.g0 y = G l.m y := by
  rw [pullback, k.g0 (k.lands_Z hy)]
  exact k.g_YZ hy

lemma omega_YZ (hy : y ∈ k.rig.buffer) :
    k.rig.Ω0 (k.rig.YZ y) = End.omega l.m y := by
  rw [k.omega0_apply, k.inv_YZ hy, (k.land hy).a, (k.land hy).late_leg.omega_eq]

lemma b_YZ (hy : y ∈ k.rig.buffer) :
    k.bZ (k.rig.YZ y) * jacmat k.rig.YZ y = sliceCoframe (G l.m y) := by
  rw [bZ, mul_assoc, k.jac_inv_YZ hy, k.inv_YZ hy, (k.land hy).b]

end

/-! ### Initial surface -/

variable [Static.API]

lemma basin_base (x) : l.base x ∈ k.c.B :=
  k.basin (Or.inl (k.leg.base_mem x))

omit [Static.API] in
lemma σ_mem (x) : k.rig.σ x ∈ k.domain :=
  ⟨_, .inl (k.leg.base_mem _), rfl⟩

lemma σ_inv (x) : k.c.Y (k.rig.σ x) = l.base (Function.invFun l.σ x) :=
  k.c.YZ (k.basin_base _)

omit [Static.API] in
lemma σ_base (x) : k.rig.σ (l.σ x) = k.c.Z (l.base x) := by
  change k.c.Z (l.base (Function.invFun _ _)) = _
  rw [Function.leftInverse_invFun k.leg.σ_bij.1]

lemma σ_F (x) : k.rig.F (k.rig.σ x) = 0 := by
  change k.F (k.c.Y _) = _
  rw [k.σ_inv, k.F_zero, depth_base]

lemma surface : range k.rig.σ = k.domain ∩ {z | k.rig.F z = 0} := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩; exact ⟨k.σ_mem x, k.σ_F x⟩
  · rintro z ⟨hz, h⟩
    exact ⟨l.σ (sp (k.c.Y z)), by
      rw [k.σ_base, ← l.depth_eq_zero.mp (k.F_zero.mp h), k.c.ZY (k.sub hz)]⟩

lemma cd_σ : ContDiff ℝ ∞ k.rig.σ :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    ((k.c.cdZ (k.basin_base _)).comp _ k.leg.cd_base.contDiffAt).comp _ k.leg.cd_inv.contDiffAt

lemma embedding_rank :
    Topology.IsEmbedding k.rig.σ ∧ ∀ x, Function.Injective (fderiv ℝ k.rig.σ x) := by
  let f := (l.σ ∘ sp) ∘ k.c.Y
  have cd x : ContDiffAt ℝ ∞ f (k.rig.σ x) :=
    (k.leg.cd_σ.comp contDiff_sp).contDiffAt.comp _ (k.c.cdY (k.sub (k.σ_mem _)))
  have left : Function.LeftInverse f k.rig.σ := by
    intro x
    simp only [f, Function.comp_apply, k.σ_inv, sp_base]
    exact Function.rightInverse_invFun k.leg.σ_bij.2 _
  refine ⟨⟨Topology.isInducing_iff_nhds.mpr fun x => ?_, left.injective⟩, fun x => ?_⟩
  · have hc := (cd x).continuousAt.tendsto
    rw [left x] at hc
    refine le_antisymm (tendsto_iff_comap.mp (k.cd_σ.continuous.tendsto x)) ?_
    have h := comap_mono (m := k.rig.σ) (tendsto_iff_comap.mp hc)
    rwa [comap_comap, left.id, comap_id] at h
  · have e := fderiv_comp x ((cd x).differentiableAt (by decide))
      (k.cd_σ.differentiable (by decide) x)
    rw [left.id, fderiv_id] at e
    exact Function.LeftInverse.injective (g := fderiv ℝ f (k.rig.σ x))
      (fun v => congrArg (· v) e.symm)

end Collar

/-! ### Data under the surface map -/

variable {x : V 3}

lemma data_comp [SurfaceAPI] [SecondAPI] {g : Lor (flat 4)} {φ : V 4 → V 4}
    (hm : IsMetricAt 1 g.mat (φ (tx 0 x))) (hc : (g.cone (φ (tx 0 x))).Good)
    (cd : ContDiffAt ℝ 2 φ (tx 0 x)) (hd : (jacmat φ (tx 0 x)).det ≠ 0)
    (ht : ((g.cone (φ (tx 0 x))).pull (jacmat φ (tx 0 x))).temporal (Pi.single 0 1)) :
    g.data (φ ∘ tx 0) x = sliceData (pullback φ g.mat) 0 x := by
  have hp := hc.pull hd
  have hs := hp.sliced ht
  have he := hp.slice_eq ht
  have hn := hc.normal_pull (A := sliceIncl 3) hd (by rw [pull_mul]; exact hs.sliceIncl_posDef)
  have ht' : ContDiffAt ℝ 2 (tx 0) x := contDiffAt_const.tx contDiffAt_id
  have dt := ht'.differentiableAt (by decide)
  have d := cd.differentiableAt (by decide)
  rw [← he, hs.normal_sliceIncl] at hn
  have ej : jac (flat 3) (flat 4) (φ ∘ tx 0) x = jacmat (φ ∘ tx 0) x := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [jac_flat_mulVec, jacmat_mulVec]
  rw [Lor.data, sliceData, Lor.flat_first, pullback_comp d dt, slice_pullback,
    Lor.dataK, Lor.flat_second, Lor.normal, ej, jacmat_comp d dt, jacmat_tx_eq_sliceIncl]
  rw [Function.comp_apply, ← hn, second_postcomp hm ht' cd hd EventuallyEq.rfl]
  rfl

lemma chart_temporal {φ : V 4 → V 4} (cd : DifferentiableAt ℝ φ (tx 0 x))
    (hd : (jacmat φ (tx 0 x)).det ≠ 0) {c : Cone 4} {u v : V 4 → ℝ}
    (hu : DifferentiableAt ℝ u (φ (tx 0 x))) (ht : c.temporal (grad u (φ (tx 0 x))))
    (hv : DifferentiableAt ℝ v (tx 0 x)) (hp : 0 < v (tx 0 x))
    (he : (fun q => u (φ q)) =ᶠ[𝓝 (tx 0 x)] fun q => v q * q 0) :
    (c.pull (jacmat φ (tx 0 x))).temporal (Pi.single 0 1) := by
  have h := (c.pull_temporal hd).mpr ht
  rw [← grad_comp_transpose hu cd, grad_congr he, grad_mul hv (differentiableAt_apply 0 _),
    tx_zero, zero_smul, zero_add, grad_proj] at h
  exact (Cone.temporal_smul_iff _ hp).mp h

def flipTime (l : Leg) (p : V 4) :=
  tx (-p 0) (Function.invFun l.σ (sp p))

lemma flip_zero (l : Leg) (x : V 3) :
    l.flipTime (tx 0 x) = tx 0 (Function.invFun l.σ x) := by simp [flipTime]

namespace Good
variable (hl : l.Good ∞)
include hl

lemma cd_flip : ContDiff ℝ ∞ l.flipTime :=
  (contDiff_apply ℝ ℝ _).neg.tx (hl.cd_inv.comp contDiff_sp)

lemma det_flip (p : V 4) : (jacmat l.flipTime p).det ≠ 0 := by
  have cd : ContDiff ℝ ∞ (fun q : V 4 => tx (-q 0) (l.σ (sp q))) :=
    (contDiff_apply ℝ ℝ _).neg.tx (hl.cd_σ.comp contDiff_sp)
  refine (det_of_local_leftInv (hl.cd_flip.differentiable (by decide) _)
    (cd.differentiable (by decide) _) (Eventually.of_forall fun q => ?_)).1
  simp [flipTime, Function.rightInverse_invFun hl.σ_bij.2 _]

lemma flip_derivative (p : V 4) : jacmat l.flipTime p 0 0 < 0 := by
  have h : jacmat l.flipTime p 0 = -Pi.single 0 1 := by
    rw [← grad_row (hl.cd_flip.differentiable (by decide) _)]
    simp [flipTime, grad_neg, grad_proj]
  rw [h]
  simp

lemma det_shift (p : V 4) : (jacmat l.shift p).det ≠ 0 :=
  (det_of_local_leftInv (hl.cd_shift.differentiable (by decide) _)
    ((hl.cd_depth.tx contDiff_sp).differentiable (by decide) _)
    (Eventually.of_forall fun q => by simp)).1

lemma shift_metric (x : V 3) :
    IsMetricAt ∞ (pullback l.shift l.physical) (tx 0 x) :=
  IsMetricAt.pullback (by
    rw [shift_tx_zero]
    exact (hl.eqs (hl.base_mem x)).reg.phys (hl.Ω_base_pos x).ne')
    hl.cd_shift.contDiffAt (hl.det_shift _)

lemma shift_sliced (x : V 3) :
    Sliced (pullback l.shift l.physical (tx 0 x)) := by
  have hc := (hl.eqs (hl.base_mem x)).sliced.good
  have hp := hc.pull (hl.det_shift (tx 0 x))
  rw [pullback, shift_tx_zero, physical, smul_pull]
  apply Sliced.smul _ (pow_pos (inv_pos.mpr (hl.Ω_base_pos x)) 2)
  exact hp.sliced (chart_temporal (hl.cd_shift.differentiable (by decide) _)
    (hl.det_shift _) (hl.cd_depth.differentiable (by decide) _)
    (by rw [shift_tx_zero]; exact hl.temporal_base x) (differentiableAt_const (1:ℝ))
    zero_lt_one (Eventually.of_forall fun q => by simp))

lemma slice_flip [SecondAPI] (x : V 3) :
    Coord.sliceData (pullback l.flipTime (pullback l.shift l.physical)) 0 x = l.d x := by
  rw [sliceData_pullback_neg ((hl.shift_metric _).of_le (by decide))
    (hl.shift_sliced _) ((hl.cd_flip.of_le (by decide)).contDiffAt)
    (ψ := Function.invFun l.σ) (Eventually.of_forall (l.flip_zero))
    (hl.det_flip _) (hl.flip_derivative _),
    hl.sliceData, Data.flipK_pullback, Data.flipK_flipK,
    ← Data.pullback_comp _ (hl.cd_σ.differentiable (by decide) _)
      (hl.cd_inv.differentiable (by decide) _),
    (Function.rightInverse_invFun hl.σ_bij.2).id, Data.pullback_id]

end Good

namespace Collar
variable (k : Collar l)

def chart := k.c.Z ∘ (l.shift ∘ l.flipTime)

lemma chart_slice : k.chart ∘ tx 0 = k.rig.σ := by
  funext x
  simp [chart, flip_zero]
  rfl

lemma phys_Z (hz : z ∈ k.c.U) :
    k.rig.lor.mat z = pullback k.c.Y l.physical z := by
  change (k.rig.Ω0 z)⁻¹ ^ 2 • k.rig.g0 z = _
  rw [k.omega0, k.g0 hz]
  change Cartan.phys k.gZ k.omegaZ z = _
  rw [gZ, omegaZ, phys_pull, pullback, pullback]
  unfold Skeleton.conf Skeleton.omega
  rw [phys_scale _ (k.dress.pos _).ne']
  rfl

lemma pull_Z (hp : p ∈ k.c.B) : pullback k.c.Z k.rig.lor.mat p = l.physical p := by
  rw [pullback, k.phys_Z (k.c.to_Z hp), pullback, ← pull_mul, k.c.YZ hp]
  have he : k.c.Y ∘ k.c.Z =ᶠ[𝓝 p] id := by
    filter_upwards [k.c.isOpen.mem_nhds hp] with q hq using k.c.YZ hq
  rw [← jacmat_comp (k.c.dY (k.c.to_Z hp)) (k.c.dZ hp),
    he.jacmat_eq, jacmat_id, pull_one]

variable [Static.API]

lemma chart_basin : (l.shift ∘ l.flipTime) (tx 0 x) ∈ k.c.B := by
  simpa only [Function.comp_apply, flip_zero, shift_tx_zero] using
    (k.basin_base (Function.invFun l.σ x))

lemma chart_cd : ContDiffAt ℝ ∞ k.chart (tx 0 x) :=
  (k.c.cdZ k.chart_basin).comp _ (k.leg.cd_shift.comp k.leg.cd_flip).contDiffAt

lemma chart_det : (jacmat k.chart (tx 0 x)).det ≠ 0 := by
  rw [chart, jacmat_comp (k.c.dZ k.chart_basin)
      ((k.leg.cd_shift.comp k.leg.cd_flip).differentiable (by decide) _),
    jacmat_comp (k.leg.cd_shift.differentiable (by decide) _)
      (k.leg.cd_flip.differentiable (by decide) _), Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (k.det_Z k.chart_basin) (mul_ne_zero (k.leg.det_shift _) (k.leg.det_flip _))

lemma chart_phys : pullback k.chart k.rig.lor.mat =ᶠ[𝓝 (tx 0 x)]
    pullback l.flipTime (pullback l.shift l.physical) := by
  have d := k.leg.cd_shift.comp k.leg.cd_flip
  filter_upwards [d.continuous.continuousAt (k.c.isOpen.mem_nhds k.chart_basin)]
    with p hp
  rw [chart, pullback_comp (k.c.dZ hp) (d.differentiable (by decide) _),
    ← pullback_comp (k.leg.cd_shift.differentiable (by decide) _)
      (k.leg.cd_flip.differentiable (by decide) _),
    pullback, k.pull_Z hp]; rfl

lemma chart_mem : k.chart (tx 0 x) ∈ k.c.U := k.c.to_Z k.chart_basin

lemma chart_nonzero : k.rig.Ω0 (k.chart (tx 0 x)) ≠ 0 := by
  rw [k.omega0_apply, chart, Function.comp_apply, k.c.YZ k.chart_basin,
    Function.comp_apply, flip_zero, shift_tx_zero]
  exact (mul_pos (k.dress.pos _) (k.leg.Ω_base_pos _)).ne'

lemma base_metric [CurvatureAPI] :
    IsMetricAt 1 k.rig.lor.mat (k.chart (tx 0 x)) := by
  have h := (k.vacZ (k.chart_mem (x := x))).phys (by rw [← k.omega0]; exact k.chart_nonzero)
  refine (h.of_le (by decide)).congr ?_
  filter_upwards [k.c.open_U.mem_nhds k.chart_mem] with z hz
  change (k.rig.Ω0 z)⁻¹ ^ 2 • k.rig.g0 z = _
  rw [k.omega0, k.g0 hz]; rfl

lemma base_temporal :
    (k.rig.lor.cone (k.chart (tx 0 x))).Good ∧
      (k.rig.lor.cone (k.chart (tx 0 x))).temporal (grad (fun q => -k.rig.F q) (k.chart (tx 0 x))) := by
  have hf : k.rig.F (k.chart (tx 0 x)) = 0 := by
    rw [← Function.comp_apply (f := k.chart), k.chart_slice, k.σ_F]
  obtain ⟨hs, ht⟩ := k.times (k.chart_mem (x := x))
  have hp := sq_pos_of_ne_zero (inv_ne_zero (k.chart_nonzero (x := x)))
  have e : k.rig.lor.cone (k.chart (tx 0 x)) = _ := Cone.ofSlice_smul hp _
  rw [e, Cone.scale_temporal _ hp, grad_neg]
  exact ⟨hs.good.scale hp, ht hf.le⟩

lemma chart_orientation :
    ((k.rig.lor.cone (k.chart (tx 0 x))).pull (jacmat k.chart (tx 0 x))).temporal
      (Pi.single 0 1) := by
  have cd := k.leg.cd_shift.comp k.leg.cd_flip
  refine chart_temporal (k.chart_cd.differentiableAt (by decide)) k.chart_det
    (((k.cd_F_rig k.chart_mem).differentiableAt (by decide)).neg)
    k.base_temporal.2
    (((k.cd_pad.comp cd).differentiable (by decide) _).inv (k.pad_pos _).ne')
    (inv_pos.mpr (k.pad_pos _)) ?_
  filter_upwards [cd.continuous.continuousAt (k.c.isOpen.mem_nhds k.chart_basin)]
    with p hp
  change -k.F (k.c.Y (k.c.Z _)) = (k.pad ((l.shift ∘ l.flipTime) p))⁻¹ * p 0
  rw [k.c.YZ hp, k.F_eq, Function.comp_apply, depth_shift, flipTime, tx_zero]
  rw [neg_div, neg_neg, div_eq_inv_mul]

theorem data [CurvatureAPI] [SurfaceAPI] [SecondAPI] : k.rig.data = l.d := by
  funext x
  rw [Rig.data, ← k.chart_slice,
    data_comp k.base_metric k.base_temporal.1
      (k.chart_cd.of_le (by decide)) k.chart_det k.chart_orientation,
    sliceData_congr k.chart_phys, k.leg.slice_flip]

end Collar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg
