module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Drive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps

/-!
# Patching the leg

We have the long-slab solution in swept/shifted core coordinates.
Now put the metric in the macroscopic canvas and paste with
the exterior, allowing updates as in `Move`. The result is valid
through the larger sector, up to and including the conformal
boundary. We transfer the sharp estimates (`Trip`); also we
transfer smooth dependence of the family at launch.
Then we construct pieces, with a slightly narrower sector for the
outflow condition; finally we assemble `Trek.API`.

For most of the geometry we work in the real coordinates;
`Board` packages the needed inequalities (including margins).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped RealLinear

open _root_.Set _root_.Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open Layer (Window grade)
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Request] [Design]

section
open scoped Ultra.Auction

section Real
variable [Moment]

/-- Working sector (before imposing the wall radius). -/
def Lane (b : Band) (R : ℝ) (p : V 4) :=
  t p ∈ Icc (start b R) target ∧ gate b (start b R) p ≤ 0

structure Board (b : Band) (R : ℝ) : Prop where
  band : b.Ok
  late : 100000 ≤ start b R
  radius : 0 < R
  early : m * start b R ≤ r0 / 10
  shift : |m * b.shift| ≤ r0 / 10
  clear : 100 * r0 < π / 2
  delay : ∀ s ∈ Icc (start b R) target, |lag (start b R) s| ≤ b.gap

variable {b : Band} {R : ℝ} {p q : V 4}

lemma Lane.route (hp : Lane b R p) (hu : 1 ≤ ret p) :
    route b R target 0 p :=
  route_iff.mpr ⟨hp.1, hu, hp.2⟩

def cut (R : ℝ) := m * (2 * R)
def finish (b : Band) := 6 * r0 - m * b.shift

lemma lower_diff (b : Band) (R : ℝ) (q : V 4) :
    m * (t (sink b q) - start b R) = t q - cut R := by
  rw [t_sink, start, add_sub_add_right_eq_sub, mul_sub, mul_inv_cancel_left₀ m_pos.ne']
  rfl

lemma upper_diff (b : Band) (q : V 4) :
    m * (target - t (sink b q)) = finish b - t q := by
  rw [t_sink, target, mul_sub, mul_div_cancel₀ _ m_pos.ne', mul_add,
    mul_inv_cancel_left₀ m_pos.ne', finish, add_comm, sub_add_eq_sub_sub]

lemma lower_iff :
    start b R ≤ t (sink b q) ↔ cut R ≤ t q := by
  rw [← sub_nonneg (a := t q), ← lower_diff b, mul_nonneg_iff_of_pos_left m_pos,
    sub_nonneg]

lemma upper_iff : t (sink b q) ≤ target ↔ t q ≤ finish b := by
  rw [← sub_nonneg (a := finish b), ← upper_diff, mul_nonneg_iff_of_pos_left m_pos,
    sub_nonneg]

lemma time_iff :
    t (sink b q) ∈ Icc (start b R) target ↔ t q ∈ Icc (cut R) (finish b) :=
  and_congr lower_iff upper_iff

namespace Board

variable (s : Board b R)
include s

lemma early_r : cut R < r0 / 2 := by
  have h := s.early
  rw [start, mul_add] at h
  unfold cut
  rlinear [h, s.shift, r0_pos]

lemma window : 0 < cut R ∧ 5 * r0 < finish b ∧ finish b < 7 * r0 :=
  ⟨mul_pos m_pos (mul_pos (by norm_num) s.radius),
    by unfold finish; rlinear [s.shift, r0_pos]⟩

lemma lane_time (hp : Lane b R (sink b q)) : |t q| < 8 * r0 := by
  rlinear [time_iff.mp hp.1, s.window]

lemma spark_clock (hq : q ∈ Launch.sparkSlab) :
    t (sink b q) ∈ Ioo (start b R) target := by
  have ht : |t q - r0| ≤ r0 / 10 := hq.1
  rw [mem_Ioo, ← sub_pos (a := t (sink b q)), ← sub_pos (a := target),
    ← mul_pos_iff_of_pos_left m_pos, lower_diff]
  refine ⟨by rlinear [ht, s.early_r], ?_⟩
  rw [← mul_pos_iff_of_pos_left m_pos, upper_diff]
  rlinear [ht, s.window]

lemma front (hp : Lane b R p) (hu : ret p ≤ 2) :
    0 < t p ∧ 0.8 * t p ≤ r p ∧ 20000 < r p := by
  rlinear [hp.1, hu, ret_eq p, s.late]

omit s in
lemma core_bound (hp : Lane b R p) (hu : 1 ≤ ret p) :
    r (rise b p) ≤ 6 * r0 := by
  rw [r_rise, ← le_div_iff₀' m_pos]
  exact (sub_pos.mp (zero_lt_one.trans_le hu)).le.trans hp.1.2

lemma within (hp : Lane b R p) (hu : 1 ≤ ret p) :
    r (rise b p) < π / 2 := by
  rlinear [core_bound hp hu, s.clear, r0_pos]

omit s in
lemma here_time (hp : Here b R p) : t p ∈ Icc (start b R) target :=
  ⟨hp.lo, hp.hi.trans (div_le_div_of_nonneg_right (by rlinear [r0_pos]) m_pos.le)⟩

lemma here_gate (hp : Here b R p) : gate b (start b R) p ≤ -b.gap :=
  gate_here s.band (s.delay _ (here_time hp)) hp

lemma lane (hp : Here b R p) : Lane b R p :=
  ⟨here_time hp, (s.here_gate hp).trans (neg_nonpos.mpr s.band.pos.le)⟩

end Board

def core (b : Band) (g : Rep) : Rep :=
  Canvas.dilate m⁻¹ (Canvas.shift b.shift (Canvas.coat m g))

lemma core_eq (b : Band) (g : Rep) (q : V 4) :
    core b g q = Canvas.factor 1 q ^ 2 • g (sink b q) := by
  change Real.cos (m * r (sink b q)) ^ 2 • g (sink b q) = _
  rw [r_sink, mul_inv_cancel_left₀ m_pos.ne', Canvas.factor, one_mul]

def paste (b : Band) (u : Use) (a : Arena) (y g : Rep) :=
  overcoat y (fun q =>
    if 1.5 ≤ ret (sink b q) then core b g q else a.ext u q)

lemma paste_again (b : Band) (u : Use) (a : Arena) (y z g : Rep) :
    overcoat y (paste b u a z g) = paste b u a y g := by
  funext q
  simp only [paste, overcoat]
  split <;> rfl

def BaseCoast (e : Rep) :=
  ∀ q, |t q| ≤ 8 * r0 → r q ≤ π / 2 → m * 20000 ≤ r q →
    Canvas.Valid 1 ∞ e q

variable {e : Rep}

lemma BaseCoast.update [Canvas.API] (he : BaseCoast e) {y : Rep} (hy : Move e y) :
    BaseCoast y := by
  intro q ht hr hl
  obtain ⟨heq, hv⟩ := hy q ht hr
  rcases le_total (100 * r0) (r q) with h|h
  · exact hv h
  exact Canvas.API.valid_congr (he q ht hr hl)
    (heq (h.trans (by rlinear [r0_pos]))).symm

/-- Hypotheses after sweeping. -/
structure Land (k : ℕ∞ω) (b : Band) (u : Use) (a : Arena) (c : Cabin) (y g : Rep) :
    Prop extends Board b c.R where
  good : (track b u a c.R).Good k
  travel : Travel k b u a c g
  update : Move (a.ext u) y
  base : BaseCoast (a.ext u)
  port : (c.port b y).Ok (k + 100)
  entry_ok : (Cabin.mk c.R (c.over y)).Ok b (k + 100) y

variable {k : ℕ∞ω} {u : Use} {a : Arena} {c : Cabin} {y g z : Rep}

omit [Request] [Design] [Moment] in
lemma radius_ball : q ∈ Canvas.ball 1 ↔ r q ≤ π / 2 := by
  change 1 * r q ≤ _ ↔ _
  rw [one_mul]

omit [Request] [Design] [Moment] in
lemma interior_nhds (hr : r q < π / 2) :
    ∀ᶠ x in 𝓝 q, r x < π / 2 :=
  continuous_r.continuousAt.eventually (gt_mem_nhds hr)

lemma via_core (hr : r q < π / 2) (h : g =ᶠ[𝓝 (sink b q)] inCore b z) :
    core b g =ᶠ[𝓝 q] z := by
  filter_upwards [interior_nhds hr, (sink_cont b).continuousAt.eventually h]
    with x hx he
  rw [core_eq, he]
  exact (from_inCore b z hx).symm

lemma in_core (hr : r (rise b p) < π / 2) (h : z =ᶠ[𝓝 (rise b p)] core b g) :
    inCore b z =ᶠ[𝓝 p] g := by
  filter_upwards [(rise_cont b).continuousAt.eventually (h.and (interior_nhds hr))]
    with x hx
  rw [inCore, Function.comp_apply, Canvas.phys, hx.1, core_eq, sink_rise]
  exact inv_smul_smul₀ (pow_ne_zero 2 (Canvas.factor_pos zero_lt_one
    (by rw [one_mul]; exact hx.2)).ne') _

namespace Land
variable (s : Land k b u a c y g)
include s

lemma within_q (hp : Lane b c.R (sink b q)) (hu : 1 ≤ ret (sink b q)) :
    r q < π / 2 :=
  rise_sink b q ▸ s.within hp hu

lemma collar (hp : Lane b c.R (sink b q)) (hu : 1 ≤ ret (sink b q))
    (hl : ret (sink b q) ≤ 2) :
    core b g =ᶠ[𝓝 q] a.ext u := by
  obtain ⟨ht, hr, -⟩ := s.front hp hl
  apply via_core (s.within_q hp hu)
  exact (s.travel.collar _ (hp.route hu) hl).trans (reference_outer b u a ht hr)

lemma inner (hp : Lane b c.R (sink b q)) (hu : 1 ≤ ret (sink b q)) :
    paste b u a y g =ᶠ[𝓝 q] core b g := by
  have hr := Board.core_bound hp hu
  rw [rise_sink] at hr
  refine (overcoat_inner (hr.trans_lt (by rlinear [r0_pos]))).trans ?_
  rcases lt_or_ge 1.5 (ret (sink b q)) with h|h
  · filter_upwards [((continuous_ret.comp (sink_cont b)).tendsto q).eventually
      (lt_mem_nhds h)] with x hx
    exact ite_eq_left (le_of_lt hx)
  · filter_upwards [s.collar hp hu (h.trans (by norm_num))] with x hx
    exact (ite_eq_left_iff.mpr fun _ => hx.symm)

lemma core_germ (hp : Lane b c.R p) (hu : 1 ≤ ret p) :
    inCore b (paste b u a y g) =ᶠ[𝓝 p] g :=
  in_core (s.within hp hu)
    (s.inner (by rwa [sink_rise]) (by rwa [sink_rise]))

lemma exterior (hp : Lane b c.R (sink b q)) (hr : r q ≤ π / 2)
    (hl : ret (sink b q) ≤ 2) :
    paste b u a y g =ᶠ[𝓝 q] y := by
  rcases lt_or_ge (300 * r0) (r q) with h|h
  · exact overcoat_outer h
  have he := (s.update _ (s.lane_time hp).le hr).1 (h.trans (by rlinear [r0_pos]))
  rcases le_or_gt 1 (ret (sink b q)) with hu|hu
  · exact (s.inner hp hu).trans ((s.collar hp hu hl).trans he.symm)
  refine (overcoat_congr (he.trans ?_)).1
  filter_upwards [((continuous_ret.comp (sink_cont b)).tendsto q).eventually
      (gt_mem_nhds (hu.trans (by norm_num : (1:ℝ) < 1.5)))] with x hx
  exact (ite_eq_right (not_le.mpr hx)).symm

variable [Canvas.API]

omit [Canvas.API] in
lemma two : 2 ≤ k := le_trans (by decide) s.good.high

lemma valid_core (hp : Lane b c.R p) (hu : 1 ≤ ret p) :
    ∀ᶠ x in 𝓝 p, Canvas.Valid m k (Canvas.coat m g) x := by
  filter_upwards [(s.travel.regular _ (hp.route hu)).eventually_nhds,
    s.travel.solution _ (hp.route hu),
    (rise_cont b).continuousAt.eventually (interior_nhds (s.within hp hu))]
    with x hreg hv hr
  rw [r_rise] at hr
  exact Canvas.API.valid_coat m_pos s.two s.good.top hr
    (hreg.mono fun _ hx => hx.1) (hreg.mono fun _ hx => hx.2) hv

lemma valid (hp : Lane b c.R (sink b q)) (hr : r q ≤ π / 2) :
    ∀ᶠ x in 𝓝 q, x ∈ Canvas.ball 1 → Canvas.Valid 1 k (paste b u a y g) x := by
  rcases le_or_gt 1 (ret (sink b q)) with hu|hu
  · filter_upwards [(s.inner hp hu).eventuallyEq_nhds,
      (sink_cont b).continuousAt.eventually (s.valid_core hp hu)] with x he hv _
    apply Canvas.API.valid_congr _ he.symm
    have h1 : Canvas.Valid m k (Canvas.shift b.shift (Canvas.coat m g)) (m⁻¹ • x) :=
      Canvas.API.valid_shift hv
    have h2 := Canvas.API.valid_dilate (inv_pos.mpr m_pos) h1
    rw [mul_inv_cancel₀ m_pos.ne'] at h2
    exact h2
  have hl : ret (sink b q) ≤ 2 := hu.le.trans (by norm_num)
  have ho : m * 20000 < r q := by
    rw [← rise_sink b q, r_rise]
    exact mul_lt_mul_of_pos_left (s.front hp hl).2.2 m_pos
  filter_upwards [(s.exterior hp hr hl).eventuallyEq_nhds,
    continuous_t.abs.continuousAt.eventually (gt_mem_nhds (s.lane_time hp)),
    continuous_r.continuousAt.eventually (lt_mem_nhds ho)] with x he ht ho hx
  have h := s.base.update s.update x (le_of_lt ht) (radius_ball.mp hx) (le_of_lt ho)
  exact Canvas.API.valid_congr (h.of_le s.two s.good.top) he.symm

end Land

/-! ### Smooth dependence at launch -/

lemma full_lane (hf : b.full = true) (ht : t p ∈ Ioo (start b R) target) :
    Lane b R p :=
  ⟨Ioo_subset_Icc_self ht, by rw [gate, ite_eq_left hf]; norm_num⟩

lemma tends_paste [Canvas.API]
    {I : Type} [TopologicalSpace I] {A : Set I} {f : I → Cabin} {g : I → Rep}
    (hf : b.full = true)
    (hp : Paths A b u a f g) (hr : ∀ i ∈ A, (f i).R = R)
    (hl : ∀ i ∈ A, Land ∞ b u a (f i) (a.ext u) (g i))
    (i : I) (hi : i ∈ A) :
    TendsCOn ∞ (𝓝[A] i) (fun j => paste b u a (a.ext u) (g j))
      (paste b u a (a.ext u) (g i)) Launch.sparkSlab := by
  intro q hq
  have s := hl i hi
  have ht := s.spark_clock hq
  have hc : ContinuousAt (ret ∘ sink b) q :=
    (continuous_ret.comp (sink_cont b)).continuousAt
  rcases lt_or_ge 1 (ret (sink b q)) with h|h
  · have hu := (cd_sink (k := ∞) b).contDiffAt.tendsCAt.andThen
      ((hp i hi).2 _ ((full_lane hf ht).route h.le) ht)
    have hz : ContDiffAt ℝ ∞ (fun x => Canvas.factor 1 x ^ 2) q :=
      (Canvas.API.smooth_factor.contDiffAt.comp _
        (contDiffAt_const.prodMk contDiffAt_id)).pow _
    have htends := (hz.tendsCAt.prodMk hu).andThen
      (contDiffAt_id.fst.smul contDiffAt_id.snd).tendsCAt
    have e : ∀ᶠ x in 𝓝 q, ∀ j ∈ A,
        Canvas.factor 1 x ^ 2 • g j (sink b x) = paste b u a (a.ext u) (g j) x := by
      filter_upwards [hc.eventually (lt_mem_nhds h),
        ((continuous_t.comp (sink_cont b)).tendsto q).eventually
          (isOpen_Ioo.mem_nhds ht)] with x hx ht j hj
      have eq := (hr i hi).trans (hr j hj).symm
      rw [eq] at ht
      rw [((hl j hj).inner (full_lane hf ht) (le_of_lt hx)).eq_of_nhds, core_eq]
    refine htends.congr ?_ (e.mono fun _ he => he i hi)
    filter_upwards [tendsto_snd.eventually e, tendsto_fst.eventually
      (show ∀ᶠ j in 𝓝[A] i, j ∈ A from self_mem_nhdsWithin)] with z he hm
    exact he _ hm
  · have hv := (s.valid (full_lane hf ht) hq.2).self_of_nhds (radius_ball.mpr hq.2)
    refine hv.cd.tendsCAt.congr ?_ .rfl
    filter_upwards [tendsto_snd.eventually (hc.eventually
      (gt_mem_nhds (h.trans_lt (by norm_num : (1:ℝ) < 1.5))))] with z hz
    simp only [paste, overcoat, ite_eq_right (show ¬1.5 ≤ ret (sink b z.2) from not_le.mpr hz)]

end Real

/-! ### Transport of the estimates -/

variable [Scene] [Sparse]

theorem board_ok {b : Band} {R : Hy ℝ} (hb : b.Ok) (hr : GoodR R) :
    Ev (Board b R) := by
  have h : Ev (100000 ≤ start b R ∧ m * start b R ≤ r0 / 10 ∧
      |m * b.shift| ≤ r0 / 10) := by
    aprice [medium_start b hr, m_start b hr, shift_small b, scales.1]
  refine ev_four (fun h hr hc hd => ⟨hb, h.1, hr, h.2.1, h.2.2, hc, hd⟩)
    h hr.positive core_clear ?_
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have ha := medium_start b hr
  aprice [lag_small ha (ha.between medium_target hx), hb.pos]

variable [Arenas] [ArenaAPI]

omit [Sparse] in
theorem coast (u : Use) : Ev (BaseCoast (arena.ext u)) := by
  have hl : u.bottomRadius Arenas.δ ≤ 20000 := by
    cases u with
    | cap =>
      change 2 - 2 * Arenas.δ ≤ _
      rlinear [ArenaAPI.δ_pos]
    | seed => change (12000:ℝ) ≤ _; norm_num
  filter_upwards [ArenaAPI.valid u] with i h
  intro q ht hr hu
  exact h q ⟨ht.trans (by rlinear [r0_pos]), hr⟩
    ((mul_le_mul_of_nonneg_left hl m_pos.le).trans hu)

theorem move (u : Use) : Ev (Move (arena.ext u) (arena.ext u)) := by
  have h : Ev (m * 20000 ≤ 100 * r0) := by aprice [scales]
  filter_upwards [coast u, h] with i he h
  exact Move.refl fun q ht hr hu => he q ht hr (h.trans hu)

variable [Canvas.API] [Canvas.EmptyAPI] [ReadyAPI] [WP.API]
    {k : ℕ∞ω} {b : Band} {u : Use} {c : Hy Cabin} {g y : Hy Rep}

theorem Data.land (d : Data k b u c) (h : Ev (Travel k b u arena c g)) :
    Ev (∀ z, Move (arena.ext u) z → Land k b u arena c z g) := by
  filter_upwards [board_ok d.ready.band_ok d.ready.radius, d.good, h, coast u,
    ReadyAPI.update d.ready] with i hb hd hi he hp
  exact fun z hz => ⟨hb, hd, hi, hz, he, (hp z hz).2, (hp z hz).1⟩

theorem Data.landed (d : Data k b u c) (h : Ev (Travel k b u arena c g))
    (hy : Ev (Move (arena.ext u) y)) :
    Ev (Land k b u arena c y g) :=
  ((d.land h).and hy).mono fun hl => hl.1 _ hl.2

theorem Data.trip [LR.Leg.Estimate] (d : Data k b u c)
    (h : Ev (Travel k b u arena c g)) (hy : Ev (Move (arena.ext u) y))
    {l : ℕ∞ω} (hl : 100 ≤ l) (hk : l + 8 ≤ k) :
    Trip l u b c y (paste b u arena y g) := by
  have he := d.landed h hy
  have hle : l ≤ k := le_self_add.trans hk
  refine ⟨d.ready.of_le hl (hle.trans le_self_add), hy, ?_, ?_, ?_, ?_⟩
  · filter_upwards [he] with i s
    intro p hp hr
    exact ((s.valid (by rw [sink_rise]; exact s.lane hp)
      (radius_ball.mp hr)).self_of_nhds hr).of_le (le_trans (by decide) hl) hle
  · filter_upwards [he] with i s
    intro p hp hr hu
    exact s.exterior (by rw [sink_rise]; exact s.lane hp)
      (radius_ball.mp hr) (by rwa [sink_rise])
  · filter_upwards [he] with i s
    intro p hp hu ht
    exact (s.core_germ (s.lane hp) hu).trans (s.travel.bottom _ ((s.lane hp).route hu) ht)
  · intro p n hp hn
    have hr := (he.and hp).mono fun hx => (hx.1.lane hx.2.1).route hx.2.2
    exact ((d.run h).speed hr ((add_le_add_left hn 8).trans hk)).drift
      ((he.and hp).mono fun hx => hx.1.core_germ (hx.1.lane hx.2.1) hx.2.2)

end

/-! ## Building a piece -/

section Tools
omit [Request] [Design]

variable {z : Rep} {q : V 4}

lemma temporal {τ : V 4 → ℝ} (hd : ContDiffAt ℝ 1 τ q)
    (ht : (Cone.ofSlice (z q)).temporal (grad τ q)) :
    (Canvas.wall 1 z).h.TemporalAt τ q := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hd, fun v hv hn => ?_⟩
  rw [jac_eq_fderiv, linCL_symm_mulVec]
  change 0 < fderiv ℝ τ q v
  rw [fderiv_eq]
  exact ht v hv hn

lemma clock_temporal (top : ℝ) (hz : Sliced (z q)) :
    (Canvas.wall 1 z).h.TemporalAt (fun x => t x - top) q := by
  apply temporal ((cd_t.of_le (by decide)).contDiffAt.sub contDiffAt_const)
  have he : grad (fun x => t x - top) q = Pi.single 0 1 := by
    funext i
    change pd i (fun x => x 0 - top) q = _
    rw [pd_sub_const, pd_proj, Pi.single_apply]
    simp only [eq_comm]
  rw [he]
  exact hz.temporal

/-- Region of validity including margins. -/
def turf (a : ℝ) (k : ℕ∞ω) (z : Rep) : Set (V 4) :=
  {q ∈ Canvas.ball a | ∀ᶠ x in 𝓝 q, x ∈ Canvas.ball a → Canvas.Valid a k z x}

variable {a : ℝ} {k : ℕ∞ω}

lemma turf_open : Canvas.Open a (turf a k z) := by
  refine ⟨fun _ h => h.1, fun q h => ?_⟩
  filter_upwards [nhdsWithin_le_nhds h.2.eventually_nhds, self_mem_nhdsWithin] with x h hx
  exact ⟨hx, h⟩

lemma turf_valid (hq : q ∈ turf a k z) : Canvas.Valid a k z q :=
  hq.2.self_of_nhds hq.1

lemma turf_local [Canvas.API] (ha : 0 < a) (hk : 2 ≤ k) (hu : k ≤ ∞) :
    (Canvas.wall a z).Local k (turf a k z) :=
  (Canvas.API.wall_good ha hk hu turf_open (fun _ => turf_valid)).toLocal

lemma copy_canvas [Canvas.API] (ha : 0 < a) (hk : 2 ≤ k) (hu : k ≤ ∞)
    {K : Set (V 4)} (hK : MapsTo (a • ·) K (turf 1 k z)) :
    (Canvas.wall a (Canvas.dilate a z)).Copy (Canvas.wall 1 z) k K (a • ·) := by
  let V' := turf 1 k z
  let U := (a • ·) ⁻¹' V'
  have he (q : V 4) : a • q ∈ Canvas.ball 1 ↔ q ∈ Canvas.ball a := by
    rw [radius_ball, r_smul ha]
    rfl
  have ho : Canvas.Open a U := by
    refine ⟨fun q h => (he q).mp h.1, fun q h => ?_⟩
    have hmap : MapsTo (a • ·) (Canvas.ball a) (Canvas.ball 1) :=
      fun x => (he x).mpr
    exact ((continuousWithinAt_id.const_smul a).tendsto_nhdsWithin hmap)
      (turf_open.mem _ h)
  have hv : ∀ x ∈ U, Canvas.Valid a k (Canvas.dilate a z) x := by
    intro x hx
    have hw := Canvas.API.valid_dilate ha (turf_valid hx)
    rwa [one_mul] at hw
  refine ⟨U, V', (Canvas.API.wall_good ha hk hu ho hv).toLocal,
    turf_local zero_lt_one hk hu, hK, ?_⟩
  have h := Canvas.API.emb_dilate (U := U) (V' := V') k z zero_lt_one ha
  rw [one_mul] at h
  exact h ho.subset (fun _ hx => hx)

lemma closed_ball : IsClosed (Canvas.ball 1) :=
  isClosed_le (continuous_const.mul continuous_r) continuous_const

lemma compact_disk {I : Set ℝ} (h : IsCompact I) :
    IsCompact {q ∈ Canvas.ball 1 | t q ∈ I} := by
  have hsrc := h.prod (isCompact_rad_le (n := 3) (π/2))
  apply (hsrc.image (continuous_fst.tx continuous_snd)).of_isClosed_subset
    (closed_ball.inter (h.isClosed.preimage continuous_t))
  exact fun q hq => ⟨(t q, sp q), ⟨hq.2, radius_ball.mp hq.1⟩, tx_sp q⟩

/-- A sublevel set cuts out no short predecessor if its normal on
the level set is forward-time oriented. -/
lemma short_step [Lor.PathTheory] {g : Lor (flat 4)}
    {U : Set (V 4)} (hg : g.GoodOn U) (hq : q ∈ U)
    {f : V 4 → ℝ} {c : ℝ} (hc : ContinuousAt f q) (hf : f q ≤ c)
    (ht : f q = c → g.TemporalAt f q) :
    ∃ V' ∈ 𝓝[U] q, ∀ y, g.Causal V' y q → f y ≤ c := by
  rcases lt_or_eq_of_le hf with h|h
  · exact ⟨{y | f y < c}, nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds h)),
      fun _ hy => le_of_lt hy.left_mem⟩
  · refine ⟨{y | g.TemporalAt f y}, (ht h).eventually hg hq, fun y hy => ?_⟩
    exact (hy.temporal_le (fun _ h => h)).trans hf

end Tools

section
variable [Moment]

/-- Use a slightly narrower sector than in the estimates for the
outflow piece. At bottom, it matches the port footprint exactly.
Through the propagation it drifts only slowly. -/
def edgeClock (b : Band) (R : ℝ) (q : V 4) :=
  gate b (start b R) (sink b q)

def sector (b : Band) (R stop : ℝ) :=
  {q ∈ Canvas.ball 1 |
    t q ∈ Icc (cut R) stop ∧ edgeClock b R q ≤ -b.gap}

def boat (b : Band) (u : Use) (a : Arena) (R : ℝ) (y g : Rep) (stop : ℝ) :
    Segment :=
  ⟨paste b u a y g, sector b R stop, {q ∈ sector b R stop | t q = cut R}⟩

def stopPort (stop : ℝ) (z : Rep) (E : Set (V 4)) : Port :=
  ⟨Canvas.wall 1 z, E, fun q => t q - stop⟩

structure Stage (k : ℕ∞ω) (b : Band) (u : Use) (a : Arena)
    (c : Cabin) (y g : Rep) (l : ℕ∞ω) (stop : ℝ) :
    Prop extends Land k b u a c y g where
  times : stop ∈ Ioc (cut c.R) (finish b)
  lo : 30 ≤ l
  le : l ≤ k

variable {k l : ℕ∞ω} {b : Band} {u : Use} {a : Arena} {c : Cabin} {y g : Rep}
    {stop : ℝ} {p q : V 4}

namespace Stage

variable (s : Stage k b u a c y g l stop)
include s

lemma low : 2 ≤ l := le_trans (by decide) s.lo
lemma high : l ≤ ∞ := s.le.trans s.good.top

lemma within_time (ht : t q ∈ Icc (cut c.R) stop) :
    t (sink b q) ∈ Icc (start b c.R) target :=
  time_iff.mpr ⟨ht.1, ht.2.trans s.times.2⟩

lemma clock_range (ht : t q ∈ Icc (cut c.R) stop) :
    t (sink b q) ∈ (track b u a c.R).interval := by
  change t (sink b q) ∈ Ioo (9 * start b c.R / 10) (11 * target / 10)
  rlinear [s.within_time ht, s.late]

lemma edge_cd (ht : t q ∈ Icc (cut c.R) stop) :
    ContDiffAt ℝ 1 (edgeClock b c.R) q :=
  ((s.good.phase _ (s.clock_range ht)).1.of_le (by decide)).comp q (cd_sink b).contDiffAt

lemma compact : IsCompact (sector b c.R stop) := by
  let K := {q ∈ Canvas.ball 1 | t q ∈ Icc (cut c.R) stop}
  have hk : IsCompact K := compact_disk isCompact_Icc
  have hc : ContinuousOn (edgeClock b c.R) K :=
    fun _ hx => (s.edge_cd hx.2).continuousAt.continuousWithinAt
  have he : sector b c.R stop = {q ∈ K | edgeClock b c.R q ≤ -b.gap} :=
    ext fun _ => and_assoc.symm
  rw [he]
  exact hk.of_isClosed_subset (hk.isClosed.isClosed_le hc continuousOn_const)
    (fun _ hx => hx.1)

lemma in_lane (hq : q ∈ sector b c.R stop) : Lane b c.R (sink b q) :=
  ⟨s.within_time hq.2.1, hq.2.2.trans (neg_nonpos.mpr s.band.pos.le)⟩

lemma contains (hp : Here b c.R p) (hu : 1 ≤ ret p) (ht : t (rise b p) ≤ stop) :
    rise b p ∈ sector b c.R stop := by
  refine ⟨radius_ball.mpr (s.within (s.lane hp) hu).le, ⟨?_, ht⟩, ?_⟩
  · rw [← lower_iff (b := b), sink_rise]
    exact hp.lo
  · rw [edgeClock, sink_rise]
    exact s.here_gate hp

lemma edge_grad (ht : t q ∈ Icc (cut c.R) stop) :
    grad (edgeClock b c.R) q = m⁻¹ • grad (gate b (start b c.R)) (sink b q) := by
  have hg : DifferentiableAt ℝ (gate b (start b c.R)) (sink b q) :=
    (s.good.phase _ (s.clock_range ht)).1.differentiableAt (by decide)
  have hs := (cd_sink (k := 1) b).differentiable (by decide) q
  funext i
  have hp : pd i (sink b) q = m⁻¹ • Pi.single i 1 := by
    change pd i (fun p => (m⁻¹ • (id : V 4 → V 4)) p + _) q = _
    rw [pd_add_const, pd_const_smul, pd_id]
  change pd i (fun p => gate b (start b c.R) (sink b p)) q = _
  rw [pd_fun_comp hg hs, hp, map_smul]
  rfl

lemma edge_temporal (hq : q ∈ sector b c.R stop) (he : edgeClock b c.R q = -b.gap) :
    (Canvas.wall 1 (paste b u a y g)).h.TemporalAt (edgeClock b c.R) q := by
  have h1 : -1 ≤ (track b u a c.R).φ (sink b q) :=
    (neg_le_neg s.band.small).trans he.ge
  have hp := s.in_lane hq
  have hu : 1 ≤ ret (sink b q) := by
    by_contra! hl
    have hz := (s.good.phase _ (s.clock_range hq.2.1)).2.2 (hl.le.trans (by norm_num))
    rlinear [hz, h1]
  have hr := s.within_q hp hu
  have hs := (s.travel.regular _ (hp.route hu)).self_of_nhds.2
  obtain ⟨h2, h3⟩ := s.travel.outflow _ (hp.route hu) h1
  have hf := pow_pos (Canvas.factor_pos zero_lt_one
    (by rw [one_mul]; exact hr)) 2
  apply temporal (s.edge_cd hq.2.1)
  rw [(s.inner hp hu).eq_of_nhds, core_eq, s.edge_grad hq.2.1,
    Cone.ofSlice_smul hf, Cone.scale_temporal _ hf]
  refine Cone.temporal.smul ((hs.good.temporal_or_neg h2).resolve_right ?_) (inv_pos.mpr m_pos)
  intro hn
  have he := hs.good.temporal_bil hs.temporal hn
  rw [bil_neg_right] at he
  exact h3.asymm (neg_neg_iff_pos.mp he)

section
variable [Canvas.API]

lemma turf_mem (hq : q ∈ sector b c.R stop) :
    q ∈ turf 1 l (paste b u a y g) :=
  ⟨hq.1, (s.valid (s.in_lane hq) (radius_ball.mp hq.1)).mono fun _ h hm =>
    (h hm).of_le s.low s.le⟩

lemma around :
    (Canvas.wall 1 (paste b u a y g)).Around l (sector b c.R stop) :=
  ⟨_, turf_local zero_lt_one s.low s.high, fun _ => s.turf_mem⟩

lemma clock : (Canvas.wall 1 (paste b u a y g)).h.TemporalOn
    (fun x => t x - stop) (sector b c.R stop) :=
  fun _ hq => clock_temporal _ (turf_valid (s.turf_mem hq)).sliced

lemma down [Lor.PathTheory] (hq : q ∈ sector b c.R stop)
    (ht : cut c.R < t q) :
    (Canvas.wall 1 (paste b u a y g)).Down (sector b c.R stop) q := by
  let W := Canvas.wall 1 (paste b u a y g)
  let U := turf 1 l (paste b u a y g)
  have hu : W.Local l U := turf_local zero_lt_one s.low s.high
  have hx := s.turf_mem hq
  obtain ⟨X, hX, hedge⟩ := short_step hu.goodOn hx
    (s.edge_cd hq.2.1).continuousAt hq.2.2 (s.edge_temporal hq)
  let V' := {z ∈ X ∩ U | cut c.R < t z}
  have hl : V' ∈ 𝓝[U] q := inter_mem (inter_mem hX self_mem_nhdsWithin)
    (nhdsWithin_le_nhds (continuous_t.continuousAt.eventually (lt_mem_nhds ht)))
  have hs : 𝓝[{z | 0 ≤ W.Ω z}] q ≤ 𝓝[U] q :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hu.isOpen.mem _ hx))
  refine ⟨V', hs hl, ?_⟩
  intro p hp
  have hm : p ∈ V' := hp.left_mem
  have htime : W.h.TemporalOn (fun z => t z - stop) V' :=
    fun _ hz => clock_temporal _ (turf_valid hz.1.2).sliced
  have hl : t p ≤ t q := (sub_le_sub_iff_right _).mp (hp.temporal_le htime)
  exact ⟨hm.1.2.1, ⟨hm.2.le, hl.trans hq.2.1.2⟩,
    hedge p (hp.mono (fun _ hz => hz.1.1))⟩

lemma piece_ok [Lor.PathTheory] : (boat b u a c.R y g stop).piece.Ok l := by
  refine ⟨s.lo, s.around, s.compact, ⟨_, s.clock⟩, (fun _ h => h.1),
    s.compact.inter_right (isClosed_eq continuous_t continuous_const), ?_⟩
  intro q h
  have hq : q ∈ sector b c.R stop := h.1
  exact s.down hq (hq.2.1.1.lt_of_ne (fun he => h.2 ⟨hq, he.symm⟩))

end

/-! ### At the entry -/

omit s in
lemma sink_tag (b : Band) (p : V 4) :
    sink b (tag p) = b.shifted p := by
  rw [sink, tag, inv_smul_smul₀ m_pos.ne']

omit s in
lemma tag_time (ht : t p = 2 * c.R) :
    t (sink b (tag p)) = start b c.R := by
  rw [sink_tag]
  exact (b.time_shifted p).trans (congrArg (· + b.shift) ht)

omit s in
lemma cut_tag :
    t (tag p) = cut c.R ↔ t p = 2 * c.R :=
  mul_right_inj' m_pos.ne'

lemma at_cut (ht : t p = 2 * c.R) :
    tag p ∈ sector b c.R stop ↔ p ∈ c.seam b := by
  have hr : tag p ∈ Canvas.ball 1 ↔ p ∈ Canvas.ball m := by
    rw [radius_ball, tag, r_smul m_pos]
    rfl
  have he : edgeClock b c.R (tag p) ≤ -b.gap ↔ b.zone (4 * b.gap) p := by
    rw [edgeClock, gate_start s.band (tag_time ht), sink_tag, Band.unshifted_shifted]
  have ht' : t (tag p) ∈ Icc (cut c.R) stop := by
    rw [cut_tag.mpr ht]
    exact ⟨le_rfl, s.times.1.le⟩
  exact ⟨fun h => ⟨hr.mp h.1, ht, he.mp h.2.2⟩,
    fun h => ⟨hr.mpr h.1, ht', he.mpr h.2.2⟩⟩

lemma from_seam (hp : p ∈ c.seam b) : tag p ∈ sector b c.R stop :=
  (s.at_cut hp.2.1).mpr hp

lemma seam_image : tag '' c.seam b = (boat b u a c.R y g stop).E := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨s.from_seam hp, cut_tag.mpr hp.2.1⟩
  · obtain ⟨p, rfl⟩ : ∃ p, tag p = q := ⟨_, smul_inv_smul₀ m_pos.ne' q⟩
    exact fun h => ⟨p, (s.at_cut (cut_tag.mp h.2)).mp h.1, rfl⟩

/-- At the seam the macroscopic piece agrees as a germ with the
(updated) core piece. -/
lemma seam_germ (hp : p ∈ c.seam b) :
    Canvas.dilate m (paste b u a y g) =ᶠ[𝓝 p] c.over y := by
  have hc : ContinuousAt tag p := continuousAt_id.const_smul m
  have hq := s.from_seam hp
  have hv := s.in_lane hq
  rcases le_total (ret (sink b (tag p))) 1 with hu|hu
  · have hg := s.exterior hv (radius_ball.mp hq.1) (hu.trans (by norm_num))
    have he : ret p ≤ b.early + 3 := by
      rw [sink_tag, Band.ret_shifted, Band.shift] at hu
      rlinear [hu]
    have heq := s.entry_ok.agree _
      (Cabin.seam_subset s.radius.le s.band.pos.le hp) he
    refine EventuallyEq.trans ?_ heq.symm
    exact hc.eventually hg
  have he := (s.core_germ hv hu).trans
    (s.travel.bottom _ (hv.route hu) (tag_time hp.2.1))
  have hr : m * rad (sp p) < 300 * r0 := by
    have h := Board.core_bound hv hu
    rw [rise_sink, tag, r_smul m_pos] at h
    rlinear [h, r0_pos]
  refine EventuallyEq.trans ?_ (Cabin.over_inner hr).symm
  filter_upwards [((sink_cont b).continuousAt.comp hc).eventually he,
    hc.eventually (interior_nhds (s.within_q hv hu))] with x hx hr
  have e : c.lrG b (sink b (tag x)) = Canvas.phys m c.g x := by
    change c.physical (b.unshifted _) = _
    rw [sink_tag, Band.unshifted_shifted]
    rfl
  change paste b u a y g (tag x) = _
  rw [Function.comp_apply] at hx
  rw [from_inCore b (paste b u a y g) hr, hx, e, tag, Canvas.factor_smul _ m_pos, one_mul]
  rw [tag, r_smul m_pos] at hr
  exact Canvas.coat_phys m_pos hr

lemma port_ok : (c.port b y).Ok l :=
  ⟨s.port.around.of_le s.low (s.le.trans le_self_add),
    s.port.compact, s.port.temporal, s.port.zero⟩

variable [Canvas.API]

lemma seam_copy :
    (c.port b y).W.Copy (Canvas.wall 1 (paste b u a y g)) l (c.port b y).S tag := by
  have h := copy_canvas m_pos s.low s.high
    (fun _ hp => s.turf_mem (s.from_seam hp))
  refine h.comp (Wall.copy_of_agree s.port_ok.around h.around ?_) (mapsTo_id _)
  intro p hp
  filter_upwards [nhdsWithin_le_nhds (s.seam_germ hp)] with q he
  exact ⟨congrArg Cone.ofSlice he, rfl, fun _ => rfl⟩

lemma bottom_port :
    (boat b u a c.R y g stop).piece.Bottom l (c.port b y) tag := by
  refine ⟨s.port_ok, s.seam_copy, s.seam_image, ?_⟩
  intro _ _
  refine .of_forall fun p hp => ⟨sub_nonneg.mpr ?_, fun he =>
    (s.at_cut (sub_eq_zero.mp he)).mp hp⟩
  exact le_of_mul_le_mul_left hp.2.1.1 m_pos

lemma top_port {E : Set (V 4)} (hc : IsCompact E) (he : E ⊆ sector b c.R stop)
    (hz : ∀ p ∈ E, t p = stop) :
    (boat b u a c.R y g stop).piece.Top l (stopPort stop (paste b u a y g) E) id := by
  have h := s.around.mono he
  refine ⟨⟨h, hc, s.clock.mono he, fun p hp => sub_eq_zero.mpr (hz p hp)⟩,
    h.copy_id, fun p hp => ⟨he hp, fun hn => ?_⟩,
    fun _ _ => .of_forall fun _ hp => sub_nonpos.mpr hp.2.1.2⟩
  exact s.times.1.ne (hn.2.symm.trans (hz p hp))

lemma ok [Lor.PathTheory] {E : Set (V 4)} (hc : IsCompact E)
    (he : E ⊆ sector b c.R stop) (hz : ∀ p ∈ E, t p = stop) :
    (boat b u a c.R y g stop).Ok l (c.port b y) (stopPort stop (paste b u a y g) E) :=
  ⟨s.piece_ok, s.bottom_port, s.top_port hc he hz⟩

end Stage

namespace Land
variable (s : Land k b u a c y g)
include s

lemma quiet_stage (hl : 30 ≤ l) (hk : l ≤ k) : Stage k b u a c y g l r0 :=
  ⟨s, by rlinear [s.window, s.early_r], hl, hk⟩

lemma seam_stage (hl : 30 ≤ l) (hk : l ≤ k) : Stage k b u a c y g l (2 * r0) :=
  ⟨s, by rlinear [s.window, s.early_r], hl, hk⟩

lemma quiet [Canvas.API] [Lor.PathTheory] (hf : b.full = true)
    (hl : 30 ≤ l) (hk : l ≤ k) :
    (boat b u a c.R y g r0).Ok l (c.port b y) (Launch.port (paste b u a y g)) := by
  let E := {q | t q = r0 ∧ r q ≤ π / 2}
  have h : E = {q ∈ Canvas.ball 1 | t q ∈ ({r0} : Set ℝ)} :=
    ext fun _ => ⟨fun h => ⟨radius_ball.mpr h.2, h.1⟩, fun h => ⟨h.2, radius_ball.mp h.1⟩⟩
  refine (s.quiet_stage hl hk).ok (E := E) (by rw [h]; exact compact_disk isCompact_singleton)
    ?_ (fun _ h => h.1)
  intro q hq
  refine ⟨radius_ball.mpr hq.2, ?_, ?_⟩
  · rw [hq.1]
    rlinear [s.early_r, r0_pos]
  · rw [edgeClock, gate, ite_eq_left hf]
    rlinear [s.band.small]

variable {w : Window}

lemma seam_compact (he : w.hi = b.hi) : IsCompact (w.seam w.gap) := by
  let D := {q ∈ Canvas.ball 1 | t q ∈ ({2 * r0} : Set ℝ)}
  let K := {q ∈ D | 1.9 * r0 ≤ r q}
  have hd : IsCompact D := compact_disk isCompact_singleton
  have hk : IsCompact K := hd.inter_right (isClosed_le continuous_const continuous_r)
  have hm : w.seam w.gap = {q ∈ K | ret q / m ≤ b.hi (ang q) + w.gap} := by
    rw [← he]
    exact ext fun _ => ⟨fun h => ⟨⟨⟨radius_ball.mpr h.2.1.2, h.1⟩, h.2.1.1⟩, h.2.2⟩,
      fun h => ⟨h.1.1.2, ⟨h.1.2, radius_ball.mp h.1.1.1⟩, h.2⟩⟩
  rw [hm]
  have hc : ContinuousOn (b.hi ∘ ang) K := by
    intro q hq
    have hr : 0 < r q := by rlinear [hq.2, r0_pos]
    have hn : ang q ≠ 0 := rad_pos_iff.mp (by rw [rad_ang hr]; norm_num)
    exact ((s.band.cd _ hn).comp q (cd_ang hr)).continuousAt.continuousWithinAt
  exact hk.of_isClosed_subset
    (hk.isClosed.isClosed_le (continuous_ret.div_const m).continuousOn
      (hc.add continuousOn_const)) (fun _ h => h.1)

lemma layer [Canvas.API] [Lor.PathTheory] (he : w.hi = b.hi) (hg : w.gap = b.gap)
    (hl : 30 ≤ l) (hk : l ≤ k) :
    (boat b u a c.R y g (2 * r0)).Ok l (c.port b y)
      (Layer.port (paste b u a y g) (w.seam w.gap)) := by
  have h := s.seam_stage hl hk
  refine h.ok (s.seam_compact he) ?_ (fun _ hq => hq.1)
  intro q hq
  have hz : t q = 2 * r0 := hq.1
  have ht : t q ∈ Icc (cut c.R) (2 * r0) := ⟨h.times.1.le.trans hz.ge, hz.le⟩
  have hd := s.delay _ (h.within_time ht)
  have hu : Layer.ret q ≤ b.hi (ang q) + b.gap := by
    rw [← he, ← hg]
    exact hq.2.2
  refine ⟨radius_ball.mpr hq.2.1.2, ht, ?_⟩
  change gate _ _ _ ≤ -b.gap
  apply (gate_le (by rlinear [s.band.pos, s.band.small])).mpr
  right
  rw [ang_sink, ret_sink_layer]
  rlinear [hd, hu]

end Land
end

/-! ## Bringing the pieces together -/

variable [Scene] [Sparse] [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI]
    [ReadyAPI] [WP.API] [LR.Leg.Estimate] [Lor.PathTheory]

theorem quiet [SparkAPI] (b : Band) (c : Hy Cabin)
    (hb : b.full = true) (hc : Ready ∞ arena.seed b c) :
    ∃ z : Hy Rep, Launch.Spark arena.seed arena.fill z ∧
      Ev (∀ y : Rep, Move arena.seed y → ∃ s : Segment,
        s.Ok ∞ (c.port b y) (Launch.port (overcoat y z))) := by
  have d : Data ∞ b (.seed .past) c := ⟨hc, by decide⟩
  obtain ⟨g, h⟩ := d.solve
  exact ⟨_, SparkAPI.pulse hb (d.trip h (move _) (by decide) le_rfl),
    (d.land h).mono fun s y hy => ⟨_, by
      rw [paste_again]
      exact (s y hy).quiet hb (by decide) le_rfl⟩⟩

theorem family [SparkAPI] [RadiationAPI]
    {I : Type} [TopologicalSpace I] (b : Band) (A : Set I) (R : Hy ℝ)
    (c : Hy (I → Cabin)) (hne : A.Nonempty) (hc : FleetReady A arena.cap b R c) :
    ∃ z : Hy (I → Rep),
      (∀ x : Hy I, Ev (x ∈ A) →
        Launch.Spark arena.cap arena.fill (z x) ∧ Density b (c x) arena.fill (z x)) ∧
      Ev (∀ x ∈ A, TendsCOn ∞ (𝓝[A] x) z (z x) Launch.sparkSlab ∧
        ∃ s : Segment, s.Ok ∞ ((c x).port b arena.cap) (Launch.port (z x))) := by
  change FleetReady A (arena.ext .cap) b R c at hc
  obtain ⟨g, h⟩ := solve_paths hc hne
  have ht (x : Hy I) (hx : Ev (x ∈ A)) :
      Ev (Travel ∞ b .cap arena (c x) (g x)) :=
    (h.and hx).mono fun hi => (hi.1 _ hi.2).1
  refine ⟨(fun x => paste b .cap arena arena.cap (g x)), ?_, ?_⟩
  · intro x hx
    have t := (fleet_data hc x hx).trip (ht x hx) (move _) (l := ∞) (by decide) le_rfl
    exact ⟨SparkAPI.pulse hc.full t, RadiationAPI.density hc.full t⟩
  · have hl : Ev (∀ x ∈ A, Land ∞ b .cap arena (c x) arena.cap (g x)) :=
      ev_forall.mpr fun x => ev_imp.mpr fun hx =>
        (fleet_data hc x hx).landed (ht x hx) (move _)
    filter_upwards [h, hc.common, hl] with i hp hr hl
    exact fun x hx => ⟨tends_paste hc.full hp hr hl x hx,
      _, (hl x hx).quiet hc.full (by decide) le_rfl⟩

theorem advance [RadiationAPI] [MarkerAPI]
    (smooth : Bool) (k : ℕ) (p : Pol) (b : Band) (c : Hy Cabin)
    (y B : Hy Rep) (w : Window)
    (hk : 30 ≤ k)
    (hc : Ready (grade smooth (cost k)) (arena.ext (.seed p)) b c)
    (hy : Ev (Move (arena.ext (.seed p)) y ∧ Fits y B))
    (hw : w.Ok k)
    (hwin : w.hi = b.hi ∧ w.early = b.early ∧ w.gap = b.gap)
    (he : Emits (grade smooth (cost k)) b c w.news) :
    ∃ s : Hy Segment,
      Ev (s.Ok (grade smooth k) (c.port b y) (Layer.port s.g (w.seam w.gap))) ∧
      Layer.LegEnd smooth k w B s.g ∧ Markers k b c y s := by
  let n := grade smooth (k + 1000)
  have hh : 100 ≤ n := by
    cases smooth
    · exact Nat.cast_le.mpr (show 100 ≤ k + 1000 by omega)
    · exact (by decide : 100 ≤ (∞ : ℕ∞ω))
  have ht : n + 8 + 100 ≤ grade smooth (cost k) := by
    cases smooth
    · change ((k + 1000 : ℕ) : ℕ∞ω) + 8 + 100 ≤ ↑(cost k)
      exact_mod_cast (show k + 1000 + 8 + 100 ≤ cost k by unfold cost; omega)
    · exact le_rfl
  have hl : 30 ≤ grade smooth k := by
    cases smooth
    · exact Nat.cast_le.mpr hk
    · exact (by decide : 30 ≤ (∞ : ℕ∞ω))
  have hn : grade smooth k ≤ n := by
    cases smooth
    · exact Nat.cast_le.mpr (show k ≤ k + 1000 by omega)
    · exact le_rfl
  have d : Data (n + 8) b (.seed p) c :=
    ⟨hc.of_le (le_add_self) ht,
      ((show (40:ℕ∞ω) ≤ 100 by decide).trans hh).trans le_self_add⟩
  obtain ⟨g, h⟩ := d.solve
  have t := d.trip h hy.left hh le_rfl
  have L := d.landed h hy.left
  have hle := hn.trans (show n ≤ n + 8 from le_self_add)
  have G := L.mono fun s => s.seam_stage hl hle
  exact ⟨boat b (.seed p) arena c.R y g (2 * r0),
    L.mono fun s => s.layer hwin.1 hwin.2.2 hl hle,
    RadiationAPI.calibrate hk t hy.right hw hwin he,
    MarkerAPI.track hk t (G.mono fun s => s.around)
      (G.mono fun s _ => s.contains)⟩

theorem provide [SparkAPI] [RadiationAPI] [MarkerAPI] : API where
  quiet := quiet
  family := family
  advance := advance

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Trek.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
