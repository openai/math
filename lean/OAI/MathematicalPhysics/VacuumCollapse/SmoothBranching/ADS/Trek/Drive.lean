module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Phase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Driving the leg

We combine the long-range estimates with wave propagation to
solve the vacuum equations, on a sector (or full balls), for
the desired long time. Initial data are on the exit slab. We
prescribe the wave gauge forcing, matching the initial solution
and the reference exterior on collars. The interior vector-field
estimates supply the a priori control for the continuation,
including strict outflow. The wave solver here is the real lemma
of `WP`.

The solution here is still in shifted core coordinates, physical
components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealLinear Ultra.Auction Ultra.JPrice

open _root_.Set _root_.Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open Layer (Window grade)
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Request] [Design]

section
variable [Moment]

def target := 6 * r0 / m

def track (b : Band) (u : Use) (a : Arena) (R : ℝ) : WP.Track where
  a := start b R
  b := target
  δ := b.gap
  Λ := lambda
  φ := gate b (start b R)
  w := marker (start b R)
  e := reference b u a

def launchpad (b : Band) (R : ℝ) (p : V 4) :=
  t p ∈ Ioo (9 * start b R / 10) (5 * start b R / 4) ∧
    1 ≤ ret p ∧ gate b (start b R) p ≤ 2 * b.gap

def route (b : Band) (R T c : ℝ) (p : V 4) :=
  LR.region (start b R) T p ∧ gate b (start b R) p ≤ c

def Travel (k : ℕ∞ω) (b : Band) (u : Use) (a : Arena) (c : Cabin) (g : Rep) :=
  (track b u a c.R).Solves k (c.lrG b) g target 0

theorem route_iff {b : Band} {R T c : ℝ} {p : V 4} :
    route b R T c p ↔ t p ∈ Icc (start b R) T ∧ 1 ≤ ret p ∧ gate b (start b R) p ≤ c := by
  rw [route, LR.region, and_assoc, ret_eq, le_sub_comm]

end

section
omit [Request] [Design]

def regular (k : ℕ∞ω) (g : Rep) (p : V 4) :=
  ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k g q ∧ Sliced (g q)

theorem metric {k k' : ℕ∞ω} {g : Rep} {p : V 4} (h : regular k g p) (hk : k' ≤ k) :
    Coord.IsMetricAt k' g p :=
  ⟨h.self_of_nhds.1.of_le hk, h.mono fun _ h => h.2.isSymm, h.self_of_nhds.2.det_ne⟩

theorem near {p : V 4} (h : LR.nearEdge p) : ret p ≤ 2 :=
  sub_le_comm.mp h

theorem ev_four {A B C D G : Hy Prop}
    (f : ∀ [UIdx], A → B → C → D → G)
    (ha : Ev A) (hb : Ev B) (hc : Ev C) (hd : Ev D) :
    Ev G :=
  hd.mp (hc.mp (hb.mp (ha.mp (.of_forall f))))

private theorem vacuum_congr {Λ : ℝ} {g g' : Rep} {p : V 4} (h : WP.Vacuum Λ g p)
    (he : g' =ᶠ[𝓝 p] g) :
    WP.Vacuum Λ g' p := by
  filter_upwards [h, he.eventuallyEq_nhds] with q hq he
  rw [Coord.ricci_congr he, he.self_of_nhds, hq]

end

variable [Scene] {b : Band} {R : Hy ℝ} {k : ℕ∞ω} {p : Hy (V 4)}

/-! ### The track -/

section
variable [Sparse]

theorem medium_target : Medium target := by
  unfold target
  aprice [scales]

theorem late (b : Band) (hr : GoodR R) :
    Ev (100 ≤ start b R ∧ 2 * start b R ≤ target) := by
  unfold target
  aprice [scales, medium_start b hr, m_start b hr]

variable [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI] [WP.API]

private theorem ref_data (b : Band) (u : Use) (ht : Medium (t p)) :
    Ev (0 < ret p →
      ContDiffAt ℝ ∞ (reference b u arena) p ∧ Sliced (reference b u arena p) ∧
      ‖reference b u arena p - eta 4‖ ≤ WP.safe ∧
      (ret p ≤ 4 → WP.Vacuum lambda (reference b u arena) p)) := by
  rw [ev_imp]
  intro hu
  have hp := hub_inside ht (good_of_ret hu)
  have h := hp.ref_quiet b u
  refine (h.metric.mono fun h => h.contDiffAt).and (h.sliced.and (Ev.and ?_ ?_))
  · change Ev (‖LR.dev (reference b u arena) p‖ ≤ WP.safe)
    aprice [h.dev.val, ht.brief, WP.API.safe_pos]
  rw [ev_imp]
  intro h4
  have hr : Ev (0.8 * t p ≤ r p) := by
    aprice [ht, h4, (show Ev (ret p = t p - r p) from .of_forall rfl)]
  filter_upwards [(hp.rim (by aprice [h4, hu])).outer_vacuum b u, ht.2, hr] with i hv ht hr
  exact vacuum_congr hv (reference_outer _ _ _ ht.1 hr)

omit [Request] [Design] [Scene] [Sparse] [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI]
    [WP.API] in
theorem ev_six {A B C D E F G : Hy Prop}
    (f : ∀ [UIdx], A → B → C → D → E → F → G)
    (ha : Ev A) (hb : Ev B) (hc : Ev C) (hd : Ev D) (he : Ev E) (hf : Ev F) :
    Ev G :=
  hf.mp (he.mp (hd.mp (hc.mp (hb.mp (ha.mp (.of_forall f))))))

theorem good (u : Use) (hb : b.Ok) (hr : GoodR R) (hk : 40 ≤ k) (htop : k ≤ ∞) :
    Ev ((track b u arena R).Good k) := by
  have ha := medium_start b hr
  have hm (q : Hy (V 4)) (hq : Ev (t q ∈ (track b u arena R).interval)) :
      Medium (t q) := by
    change Ev (9 * start b R / 10 < t q ∧ t q < 11 * (6 * r0 / m) / 10) at hq
    constructor
    · aprice [ha, hq.left]
    filter_upwards [hq, ha.2] with i h ha
    rw [← le_div_iff₀' m_pos, mul_div_assoc]
    rw [mul_div_assoc 6] at h
    rlinear [h, ha.1, div_pos r0_pos m_pos]
  refine ev_six (fun hl h₁ h₂ h₃ h₄ h₅ =>
    ⟨hk, htop, hl.1, hl.2, ⟨hb.pos, hb.small⟩, h₁, h₂, h₃, h₄, h₅⟩)
    (late b hr) ?_ ?_ ?_ ?_ ?_
  all_goals refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  · exact gate_good hb ha (hm p hp)
  · exact marker_good ha (hm p hp)
  · exact ev_imp.mpr fun hw => marker_edge b u ha (hm p hp) hw
  · have hle : k + 100 ≤ ∞ := (add_le_add_left htop 100).trans (by decide)
    filter_upwards [ref_data b u (hm p hp)] with i h
    exact fun hu => ⟨(h hu).1.of_le hle, (h hu).2.1, (h hu).2.2.1⟩
  · exact (ref_data b u (hm p hp)).mono fun h hu => (h hu.1).2.2.2 hu.2

end

/-! ### The exit solution -/

variable {u : Use} {c : Hy Cabin}

section

variable [Sparse]

omit [Sparse] in
theorem launchpad_time (hr : GoodR R) (hp : Ev (launchpad b R p)) :
    Ev (0 < R ∧ R ≤ t p ∧ t p ≤ 4 * R ∧
      R ≤ t p - b.shift ∧ t p - b.shift ≤ 4 * R) := by
  have he : Ev (0 < R ∧ |b.shift| < R / 10) := by aprice [hr.positive, hr.large]
  filter_upwards [hp, he] with i h he
  rlinear (expand := [start]) [h.1, he]

theorem launchpad_course (hr : GoodR R) (hp : Ev (launchpad b R p)) : Course p :=
  course (by aprice [fresh_R hr, scales, launchpad_time hr hp]) (hp.mono (·.2.1))

theorem launchpad_slab (hb : b.Ok) (hr : GoodR c.R) (hp : Ev (launchpad b c.R p)) :
    Ev (b.unshifted p ∈ c.slab b ∧ m * r p < π / 2 ∧ b.early ≤ ret (b.unshifted p)) := by
  have h := (launchpad_course hr hp).time
  have he : Ev (|lag (start b c.R) (t p)| ≤ b.gap) := by
    aprice [lag_small (medium_start b hr) h, hb.pos]
  filter_upwards [hp, launchpad_time hr hp, he, h.2, core_clear] with i hi ht he h hc
  have hr : m * r p < π / 2 :=
    calc m * r p
        ≤ m * t p := mul_le_mul_of_nonneg_left (by rlinear [hi.2.1, ret_eq p]) m_pos.le
      _ < _ := h.2.trans_lt hc
  refine ⟨⟨?_, ?_, gate_zone hb he hi.2.2⟩, hr, ?_⟩
  · change m * rad _ ≤ _
    rw [Band.sp_unshifted]
    exact hr.le
  · rw [Band.time_unshifted]
    exact ht.2.2.2
  · rw [Band.ret_unshifted, Band.shift]
    rlinear [hi.2.1]

end

omit [Request] [Design] [Scene] in
theorem unshifted_cont (b : Band) : Continuous b.unshifted :=
  continuous_id.add continuous_const

variable [Arenas]

structure Data (k : ℕ∞ω) (b : Band) (u : Use) (c : Hy Cabin) : Prop where
  ready : Ready (k + 100) (arena.ext u) b c
  high : 40 ≤ k

namespace Data

theorem top (d : Data k b u c) : k ≤ ∞ :=
  (le_self_add (b := (100 : ℕ∞ω))).trans d.ready.high

variable [Sparse]

private theorem collar (d : Data k b u c) (hp : Ev (launchpad b c.R p))
    (hu : Ev (ret p ≤ 3)) :
    Ev (c.lrG b =ᶠ[𝓝 p] reference b u arena) := by
  have hc := launchpad_course d.ready.radius hp
  have hf : Front p := ⟨hc, by aprice [hc.ray, hu]⟩
  filter_upwards [launchpad_slab d.ready.band_ok d.ready.radius hp, hu, d.ready.ok,
    hf.outer_ref b u] with i hi hu ho he
  apply EventuallyEq.trans _ he.symm
  have ha := ho.agree _ hi.1 (by rw [Band.ret_unshifted, Band.shift]; rlinear [hu])
  rw [outer, inCore_shift]
  exact ((unshifted_cont b).continuousAt.eventually ha).mono fun _ h => congrArg (_ • ·) h

private theorem solution [Canvas.API] (d : Data k b u c) (hp : Ev (launchpad b c.R p)) :
    Ev (regular (k + 100) (c.lrG b) p ∧ WP.Vacuum lambda (c.lrG b) p) := by
  filter_upwards [d.ready.ok, launchpad_slab d.ready.band_ok d.ready.radius hp] with i ho hi
  have hr : ∀ᶠ q in 𝓝 p, m * r q < π / 2 :=
    (continuous_const.mul continuous_r).continuousAt.eventually (gt_mem_nhds hi.2.1)
  have ht : Tendsto b.unshifted (𝓝 p) (𝓝[Canvas.ball m] (b.unshifted p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(unshifted_cont b).continuousAt, ?_⟩
    filter_upwards [hr] with q hq
    change m * rad _ ≤ _
    rw [Band.sp_unshifted]
    exact hq.le
  have hv : ∀ᶠ q in 𝓝 p, Canvas.Valid m (k + 100) (Canvas.shift (-b.shift) c.g) q :=
    (ht.eventually (ho.valid _ hi.1)).mono fun _ hq => Canvas.API.valid_shift hq
  rw [Cabin.lrG, Cabin.physical, ← Canvas.phys_shift]
  exact ⟨(hv.and hr).mono fun _ h => Canvas.API.phys_regular h.1.toBasic h.2,
    (hv.and hr).mono fun _ h => h.1.ricci h.2⟩

variable [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI]

private theorem exit_est (d : Data k b u c) (hp : Ev (launchpad b c.R p)) {n : ℕ}
    (hn : ((n + 2 : ℕ) : ℕ∞ω) ≤ k) :
    CJ bh (n + 1) (t p)⁻¹ (c.lrG b - reference b u arena) p ∧
    CJ bh (n + 1) ((t p)⁻¹ ^ 2) (gap (reference b u arena) (c.lrG b)) p := by
  have hr := d.ready.radius
  have hg := launchpad_course hr hp
  have hs := launchpad_slab d.ready.band_ok hr hp
  have hk : ((n + 1 : ℕ) : ℕ∞ω) + 1 ≤ k + 100 := by
    rw [← Nat.cast_add_one]
    exact hn.trans le_self_add
  obtain ⟨hx, hy⟩ := d.ready.bounds _ hs.left hs.right.right _ hk
  simp only [Band.shifted_unshifted] at hx hy
  change CJ bh _ _ (LR.dev (c.lrG b)) p at hx
  change CJ bh _ _ (LR.H (c.lrG b)) p at hy
  have ht : Ev (0 < t p) ∧ c.R ≐ t p ∧ m * t p ≲ (t p)⁻¹ := by
    aprice [launchpad_time hr hp, fresh_R hr, scales]
  have h := hg.ref_quiet b u
  constructor
  · simpa only [LR.dev, sub_sub_sub_cancel_right] using!
      (show CJ bh (n + 1) (t p)⁻¹
        (fun q => LR.dev (c.lrG b) q - LR.dev (reference b u arena) q) p by
          ajprice [hx, h.dev.cj hg.good (n + 1), ht])
  · unfold gap
    ajprice [hy, h.gauge.cj hg.good (n + 1), ht]

private theorem lr_regular {s : Hy LR.Slab} {g : Hy Rep} {n : ℕ}
    (hp : Course p) (hg : Ev (regular k g p ∧ WP.Vacuum lambda g p))
    (hn : ((n + 2 : ℕ) : ℕ∞ω) ≤ k) :
    Ev ((setup b u arena s g).Regular n p) := by
  filter_upwards [hg, (hp.ref_quiet b u).metric] with i hg h
  exact ⟨metric hg.1 hn, h.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top), hg.2⟩

section
variable [LR.Leg.Estimate]

/-- Test the long-range estimate at the bottom alone, to ensure
strict outflow before solving. -/
private theorem exit_speed (d : Data k b u c) (hp : Ev (launchpad b c.R p)) :
    Speed b u (c.lrG b) 6 p := by
  let s : Hy LR.Slab := slab b (start b c.R) (t p) (t p) (2 * b.gap)
  have here : Ev (s.here p) :=
    hp.mono fun h => slab_here.mpr ⟨⟨⟨le_rfl,le_rfl⟩, le_sub_comm.mp h.2.1⟩, h.2.2⟩
  have back {q : Hy (V 4)} (hq : Ev (s.here q)) : Ev (launchpad b c.R q) := by
    filter_upwards [hp, hq] with i hp hq
    obtain ⟨⟨⟨h₁,h₂⟩,hr⟩,hg⟩ := slab_here.mp hq
    exact ⟨(h₁.antisymm h₂) ▸ hp.1, le_sub_comm.mp hr, hg⟩
  have hn : ((12 + 2 : ℕ) : ℕ∞ω) ≤ k := le_trans (by decide) d.high
  have ht := (launchpad_course d.ready.radius hp).time
  have hb := d.ready.band_ok
  have sec : LR.Sector s :=
    slab_sector hb (medium_start b d.ready.radius) ht ht
      (.of_forall (by intro; rlinear [hb.pos, hb.small]))
  refine Trial.speed (n := 12)
    ⟨le_rfl, ht, ht, sec, ?_, ?_, ?_, ?_⟩ here (.inl (.of_forall rfl))
  · exact ev_forall.mpr fun _ => ev_imp.mpr fun hq =>
      lr_regular (launchpad_course d.ready.radius (back hq)) (d.solution (back hq))
        (hn.trans le_self_add)
  · exact ev_forall.mpr fun _ => ev_imp.mpr fun hq => ev_imp.mpr fun hu =>
      d.collar (back hq) (hu.mono fun h => (near h).trans (by norm_num))
  · exact fun hq => (d.exit_est (back hq) hn).2
  · exact fun hq _ => (d.exit_est (back hq) hn).1

theorem initial [WP.API] (d : Data k b u c) :
    Ev ((track b u arena c.R).Initial k (c.lrG b)) := by
  have hb := d.ready.band_ok
  refine ev_four (fun h₁ h₂ h₃ h₄ => ⟨h₁,h₂,h₃,h₄⟩) ?_ ?_ ?_ ?_
  all_goals refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  · refine Ev.and ((d.solution hp).mono fun h => h.1.self_of_nhds.1)
      (Ev.and ((d.solution hp).mono fun h => h.1.self_of_nhds.2) ?_)
    aprice [(d.exit_speed hp).tiny, WP.API.safe_pos]
  · exact (d.solution hp).right
  · exact ev_imp.mpr (d.collar hp)
  · refine ev_imp.mpr fun hl =>
      ((d.exit_speed hp).guard hb (medium_start b d.ready.radius) ?_).left
    filter_upwards [hp, hl] with i hi hl
    change -1 ≤ gate b (start b c.R) p at hl
    change launchpad b c.R p at hi
    rlinear [hi.2.2, hl, hb.small]

end

end Data

/-! ### Truncated solutions -/

structure Run (k : ℕ∞ω) (b : Band) (u : Use) (c : Hy Cabin) (T v : Hy ℝ) (g : Hy Rep) :
    Prop extends Data k b u c where
  time : Ev (T ∈ Icc (start b c.R) target)
  margin : Ev (v ∈ Icc 0 b.gap)
  solves : Ev ((track b u arena c.R).Solves k (c.lrG b) g T v)

namespace Run

variable [Sparse] {T v : Hy ℝ} {g : Hy Rep} (run : Run k b u c T v g)

include run

theorem start_ok : Medium (start b c.R) := medium_start b run.ready.radius

theorem horizon : Medium T := run.start_ok.between medium_target run.time

theorem course (hp : Ev (route b c.R T v p)) : Course p := by
  have h := hp.mono fun h => route_iff.mp h
  exact Trek.course (run.start_ok.between run.horizon h.left) h.right.left

omit [Sparse] in
theorem early (hp : Ev (route b c.R T v p))
    (he : Ev (t p < 5 * start b c.R / 4)) :
    Ev (launchpad b c.R p) := by
  filter_upwards [hp, he, run.margin] with i hi he hv
  obtain ⟨⟨hl,-⟩, hu, hg⟩ := route_iff.mp hi
  exact ⟨⟨by rlinear [hl,he], he⟩, hu, by rlinear [hg,hv]⟩
variable {n : ℕ}

omit [Sparse] run in
private theorem fade (u : Use) (hp : Ev (route b c.R T v p))
    (he : Ev (t p < 5 * start b c.R / 4)) :
    CJ bh n 1 (track b u arena c.R).fade p := by
  have hl := hp.mono fun h => h.1.1.1
  have hi : CJ bh n 1 (fun q => 12 - 10 * (t q / start b c.R)) p := by
    ajprice [LR.j_t (k := n) p, he, hl]
  exact hi.jet.comp_left (transition_jets _ _ n) (.const _)

private theorem late_fade (he : Ev (5 * start b c.R / 4 ≤ t p)) :
    Ev ((track b u arena c.R).fade =ᶠ[𝓝 p] 0) := by
  filter_upwards [he, run.start_ok.2] with i he ha
  have ht : 1.2 < t p / start b c.R := by
    rw [lt_div_iff₀ ha.1]
    rlinear [he,ha.1]
  filter_upwards [(continuous_t.div_const _).continuousAt.eventually (lt_mem_nhds ht)]
    with q hq
  apply Real.smoothTransition.zero_of_nonpos
  change 12 - 10 * (t q / start b c.R) ≤ 0
  rlinear [hq]

variable [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI]

private theorem gauge (hp : Ev (route b c.R T v p))
    (hn : ((n + 2 : ℕ) : ℕ∞ω) ≤ k) :
    CJ bh (n + 1) ((t p)⁻¹ ^ 2) (gap (reference b u arena) g) p := by
  have hi : Ev (gap (reference b u arena) g =ᶠ[𝓝 p]
      fun q => (track b u arena c.R).fade q • gap (reference b u arena) (c.lrG b) q) := by
    filter_upwards [run.solves, hp] with i h hi
    exact h.gauge _ hi
  have hc := (run.course hp).good
  rcases ev_or.mp (.of_forall (lt_or_ge (t p) (5 * start b c.R / 4))) with he|he
  · apply CJ.congr _ hc hi
    ajprice [fade (n := n + 1) u hp he, (run.exit_est (run.early hp he) hn).2]
  · refine CJ.congr (f := fun _ => 0) JetAt.zero hc ?_
    filter_upwards [hi, run.late_fade he] with i h hf
    filter_upwards [h,hf] with q hq h0
    rw [hq,h0]
    exact zero_smul ..

private theorem bottom (hp : Ev (route b c.R T v p))
    (ht : Ev (t p = start b c.R))
    (hn : ((n + 2 : ℕ) : ℕ∞ω) ≤ k) :
    CJ bh (n + 1) (t p)⁻¹ (g - reference b u arena) p := by
  have he : Ev (t p < 5 * start b c.R / 4) := by
    filter_upwards [ht, run.start_ok.2] with i ht h
    rlinear [ht,h.1]
  apply (run.exit_est (run.early hp he) hn).1.congr (run.course hp).good
  filter_upwards [hp, ht, run.solves] with i hi ht h
  exact (h.bottom _ hi ht).sub .rfl

private theorem trial (hl : 12 ≤ n) (hn : ((n + 2 : ℕ) : ℕ∞ω) ≤ k) :
    Trial b u (slab b (start b c.R) (start b c.R) T v) g n := by
  have hb := run.ready.band_ok
  have sec := slab_sector hb run.start_ok run.start_ok run.horizon
    (run.margin.mono fun h => ⟨h.1, h.2.trans (hb.small.trans (by norm_num))⟩)
  refine ⟨hl,run.start_ok,run.horizon,sec,?_,?_,?_,?_⟩
  · refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    have hr : Ev (route b c.R T v q) := hq.mono slab_here.mp
    apply Data.lr_regular (run.course hr) _ hn
    filter_upwards [run.solves,hr] with i h hi
    exact ⟨h.regular _ hi, h.solution _ hi⟩
  · exact run.solves.mono fun h _ hp hu => h.collar _ (slab_here.mp hp) (near hu)
  · exact fun hp => run.gauge (hp.mono slab_here.mp) hn
  · exact fun hp ht => run.bottom (hp.mono slab_here.mp) ht hn

variable [LR.Leg.Estimate]

theorem speed (hp : Ev (route b c.R T v p))
    (hn : (n : ℕ∞ω) + 8 ≤ k) : Speed b u g n p := by
  let l := max 12 (n + 6)
  have hl : ((l + 2 : ℕ) : ℕ∞ω) ≤ k := by
    rcases max_choice 12 (n + 6) with he|he
    · unfold l
      rw [he]
      exact le_trans (by decide) run.high
    · unfold l
      rw [he, Nat.add_assoc, Nat.cast_add]
      exact hn
  refine ((run.trial (le_max_left ..) hl).speed (hp.mono slab_here.mpr) (.inr ?_)).of_le
    (by omega)
  filter_upwards [run.solves, run.margin] with i h hv q hq hφ
  apply slab_outflow
  apply h.outflow q (slab_here.mp hq)
  change -1 ≤ gate b (start b c.R) q
  change v - gate b (start b c.R) q ≤ 1 at hφ
  rlinear [hv,hφ]

end Run

section
variable [Sparse]

theorem Data.run (d : Data k b u c) {g : Hy Rep}
    (h : Ev (Travel k b u arena c g)) :
    Run k b u c target 0 g :=
  ⟨d,(late b d.ready.radius).mono fun h => ⟨by rlinear [h],le_rfl⟩,
    .of_forall ⟨le_rfl,d.ready.band_ok.pos.le⟩,h⟩

variable [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI] [WP.API]

theorem Data.good (d : Data k b u c) :
    Ev ((track b u arena c.R).Good k) :=
  Trek.good _ d.ready.band_ok d.ready.radius d.high d.top

variable [LR.Leg.Estimate]

theorem Data.control (d : Data k b u c) :
    Ev ((track b u arena c.R).Control k (c.lrG b)) := by
  refine ev_exists.mpr ⟨min (h / target) 0.5, Ev.and ?_ ?_⟩
  · exact medium_target.2.mono fun ht => lt_min (div_pos h_pos ht.1) (by norm_num)
  refine ev_forall.mpr fun T => ev_imp.mpr fun ht =>
    ev_forall.mpr fun v => ev_imp.mpr fun hv =>
    ev_forall.mpr fun g => ev_imp.mpr fun hs =>
    ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  have run : Run k b u c T v g := ⟨d,ht,hv,hs⟩
  have speed := run.speed (n := 1) hp (le_trans (by decide) d.high)
  refine Ev.and ?_ (Ev.and ?_ (ev_imp.mpr fun hl => ?_))
  · aprice [speed.tiny, WP.API.safe_pos]
  · aprice [speed.tiny_grad le_rfl]
  have hb := d.ready.band_ok
  have he : Ev (|gate b (start b c.R) p| ≤ 2) :=
    (hl.and (hp.and run.margin)).mono fun hg =>
      abs_le.mpr ⟨hg.1,hg.2.1.2.trans (hg.2.2.2.trans (hb.small.trans (by norm_num)))⟩
  filter_upwards [speed.guard hb run.start_ok he, speed.course.pos, hp, run.time]
    with i hguard hpos hi ht
  exact ⟨hguard.2.1.trans (neg_le_neg ((min_le_left ..).trans
    (div_le_div_of_nonneg_left h_pos.le hpos (hi.1.1.2.trans ht.2)))),
    hguard.2.2.trans (neg_le_neg (min_le_right ..))⟩

/-- Long propagation. -/
theorem Data.solve (d : Data k b u c) :
    ∃ g : Hy Rep, Ev (Travel k b u arena c g) := by
  apply ev_exists.mp
  filter_upwards [d.good, d.initial, d.control] with i h₀ h₁ h₂
  exact WP.API.solve h₀ h₁ h₂

end

/-! ### Families -/

variable {I : Type} [TopologicalSpace I] {A : Set I} {fleet : Hy (I → Cabin)}

omit [Scene] [Arenas] in
def Paths [Moment] (A : Set I) (b : Band) (u : Use) (a : Arena)
    (f : I → Cabin) (g : I → Rep) :=
  ∀ x ∈ A, Travel ∞ b u a (f x) (g x) ∧
    ∀ p, route b (f x).R target 0 p → t p ∈ Ioo (start b (f x).R) target →
      TendsCAt ∞ (𝓝[A] x) g (g x) p

variable (hf : FleetReady A (arena.ext u) b R fleet)

include hf

theorem fleet_data (x : Hy I) (hx : Ev (x ∈ A)) : Data ∞ b u (fleet x) :=
  ⟨hf.ready x hx, by decide⟩

variable [Sparse] [Canvas.API]

private theorem fleet_tends (x : Hy I) (hx : Ev (x ∈ A)) :
    Ev (TendsCOn ∞ (𝓝[A] x) (fun y => (fleet y).lrG b) ((fleet x).lrG b)
      (track b u arena (fleet x).R).start) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  have h := hf.ready x hx
  filter_upwards [launchpad_slab h.band_ok h.radius hp, hx, hf.cont] with i hi hx hc
  have hr : 0 < Canvas.factor m (b.unshifted p) :=
    Canvas.factor_pos m_pos (by rw [Band.sp_unshifted]; exact hi.2.1)
  have hs : ContDiffAt ℝ ∞ (fun q => (Canvas.factor m q ^ 2)⁻¹) (b.unshifted p) :=
    ((Canvas.API.smooth_factor.contDiffAt.comp _
      (contDiffAt_const.prodMk contDiffAt_id)).pow 2).inv (pow_ne_zero 2 hr.ne')
  have hu : ContDiffAt ℝ ∞ b.unshifted p := contDiffAt_id.add contDiffAt_const
  exact hu.tendsCAt.andThen ((hs.tendsCAt.prodMk (hc x hx _ hi.1)).andThen
    (contDiffAt_id.fst.smul contDiffAt_id.snd).tendsCAt)

theorem solve_paths [ArenaAPI] [Canvas.EmptyAPI] [WP.API] [LR.Leg.Estimate]
    (hne : A.Nonempty) :
    ∃ g : Hy (I → Rep), Ev (Paths A b u arena fleet g) := by
  have hi : Ev (∀ x ∈ A, (track b u arena R).Good ∞ ∧
      ((track b u arena R).Initial ∞ ((fleet x).lrG b) ∧
        (track b u arena R).Control ∞ ((fleet x).lrG b)) ∧
      TendsCOn ∞ (𝓝[A] x) (fun y => (fleet y).lrG b) ((fleet x).lrG b)
        (track b u arena R).start) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have d := fleet_data hf x hx
    filter_upwards [hf.common, hx, d.good, d.initial, d.control, fleet_tends hf x hx]
      with i hc hx hg hs h ht
    rw [← hc x hx]
    exact ⟨hg,⟨hs,h⟩,ht⟩
  apply ev_exists.mp
  filter_upwards [hi,hf.common] with i hi hc
  obtain ⟨x,hx⟩ := hne
  obtain ⟨g, hg⟩ := WP.API.family (hi x hx).1 (fun _ => ite_eq_left hf.full)
    (fun y hy => (hi y hy).2.1) (fun y hy => (hi y hy).2.2)
  refine ⟨g, fun y hy => ?_⟩
  rw [Travel, hc y hy]
  exact hg y hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
