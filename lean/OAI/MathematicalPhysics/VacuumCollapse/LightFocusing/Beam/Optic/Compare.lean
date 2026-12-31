module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.StudyView

/-!
# Optical comparison

* Ray tracking (`TrackAPI`): compare using cumulative errors on
  each leg, and continue.
* Jacobi convergence (`FollowAPI`): with curvature identification
  and after shear correction, compare the same way.
* Shear sample means.
* Final comparison (`AgreesAPI`): also using conjugate counts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section
section
open SmoothBranching
open scoped SmoothBranching.Ultra.Grow

open Set Filter SmoothBranching.Ultra SmoothBranching.Stat
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

/-! ## State convergence via continuation in panels -/

section Track

variable {Y : Mfd 3} [Pack Y]

variable {i : Disk Y} {K : Set State}

/-- Times when the trajectory belongs to the compact panel tube form a closed set. -/
lemma Tube.closed (H : Tube (precinct i) K)
    {g : MetricField Y} {r : ℝ → StateOn Y} (ray : Ray g band r)
    {s : Set ℝ} (cs : IsClosed s) (sub : s ⊆ band) :
    IsClosed (s ∩ {t | Inside i (r t) ∧ see i (r t) ∈ K}) := by
  have foot {z : State} (m : z ∈ K) := precinct_target (H.spatial m)
  let f := fun z : State => (panel i).symm z.1
  have cc : ContinuousOn f K :=
    (panel i).continuousOn_symm.comp continuous_fst.continuousOn (fun _ m => foot m)
  let D := s ∩ (fun t => (r t).event) ⁻¹' (f '' K)
  have cD : IsClosed D :=
    (ray.cont.mono sub).preimage_isClosed_of_isClosed cs
      (H.compact.image_of_continuousOn cc).isClosed
  have inside {t} (m : t ∈ D) : Inside i (r t) := by
    obtain ⟨z, hz, e⟩ := m.2
    unfold Inside
    dsimp only at e
    rw [← e]
    exact (panel i).map_target (foot hz)
  have sub' : D ⊆ band := inter_subset_left.trans sub
  have c : ContinuousOn (see i ∘ r) D :=
    fun _ m => (ray.see_cont (sub' m) (inside m)).mono sub'
  have eq : s ∩ {t | Inside i (r t) ∧ see i (r t) ∈ K} = D ∩ (see i ∘ r) ⁻¹' K := by
    apply Set.ext; intro t; constructor
    · rintro ⟨m, v, k⟩
      exact ⟨⟨m, _, k, (panel i).left_inv v⟩, k⟩
    · rintro ⟨m, k⟩
      exact ⟨m.1, inside m, k⟩
  rw [eq]
  exact c.preimage_isClosed_of_isClosed cD H.compact.isClosed

namespace Study

variable [Freq] {W : World Y} (R : Study W) {p q : ℝ} {t : Hy ℝ} {I J : Leg}

def close (p : ℝ) (t : Hy ℝ) : Prop :=
  Looks (R.u.r p) (R.v.r t)

/-- Reference travels in the interior of the tube. -/
structure Shelter (i : Disk Y) (K : Set State) (I : Leg) : Prop where
  tube : Tube (precinct i) K
  exposed : R.Exposed i I
  interior {p : ℝ} {t : Hy ℝ} : I.Has t → When p t → see i (R.u.r p) ∈ interior K

/-- Times when test trajectory is in the tube. -/
def stays (i : Disk Y) (K : Set State) : Hy (Set ℝ) :=
  {t | Inside i (R.v.r t) ∧ see i (R.v.r t) ∈ K}

namespace Shelter
variable {R} (h : R.Shelter i K I)
include h

lemma mono (sub : J.Sub I) : R.Shelter i K J :=
  ⟨h.tube, h.exposed.mono sub, fun ht => h.interior (sub.has ht)⟩

lemma inside (ht : I.Has t) (w : When p t) : Inside i (R.u.r p) := by
  obtain ⟨_, w', v⟩ := h.exposed ht
  exact (w'.unique w) ▸ v.inside

lemma nhds (ht : I.Has t) (w : When p t) (n : R.close p t) :
    Ev (R.stays i K ∈ 𝓝[I.dom] t) := by
  obtain ⟨m, k⟩ := n (h.inside ht w)
  have v := k.open isOpen_interior (h.interior ht w)
  filter_upwards [R.test, w.active, m, v, h.exposed.sub] with j r a b z sub
  apply nhdsWithin_mono _ sub
  exact inter_mem (r.ray.inside a b) (r.ray.see_cont a b (mem_interior_iff_mem_nhds.mp z))

variable [CurvatureAPI]

lemma cruise (stay : Ev (I.dom ⊆ R.stays i K)) :
    Cruise (W.lab i) I (view i R.v) := by
  have c := h.exposed.coasts (stay.mono fun m _ ht => (m ht).1)
  refine ⟨c, ?_⟩
  intro t ht
  refine h.tube.site ?_ ?_ ((c.and ht.ev).mono fun hh => hh.1.valid _ hh.2)
  · exact (stay.and ht.ev).mono fun hh => (hh.1 hh.2).2
  · filter_upwards [c, ht.ev, h.exposed.active ht] with j hc m a
    rwa [hc.time _ m]

/-- Improvement all the way to a prospective exit. -/
lemma improve (stay : Ev (I.dom ⊆ R.stays i K))
    (a : When p I.a) (b : When q I.b) (n : R.close p I.a) :
    R.close q I.b := by
  have ip := h.inside I.left a
  have iq := h.inside I.right b
  refine Looks.of_see iq ((stay.and I.right.ev).mono fun hh => (hh.1 hh.2).1) ?_
  apply near_sub (R.see_ref b iq)
  have c := h.cruise stay
  exact (c.compare_state h.exposed.reference c.err_cumul.base
    (Budget.strict_base.mpr (near_gap (n ip).2 (R.see_ref a ip))) I.right).strict

lemma through (a : When p I.a) (b : When q I.b) (n : R.close p I.a) :
    R.close q I.b := by
  refine h.improve ?_ a b n
  apply Leg.continue_through
  · filter_upwards [R.test, h.exposed.sub] with j ht sub
    exact h.tube.closed ht.ray isClosed_Icc sub
  · filter_upwards [h.nhds I.left a n, I.left.ev] with j m l
    exact mem_of_mem_nhdsWithin l m
  · intro t ht stay
    obtain ⟨_, w, -⟩ := h.exposed ht
    exact h.nhds ht w ((h.mono (Leg.part I.left ht)).improve stay a w n)

end Shelter

variable [CurvatureAPI]

lemma all_close (w : When q t) : R.close q t := by
  refine When.propagate R.close R.when_launch R.looks_start ?_ w
  intro x m
  obtain ⟨i, v⟩ := R.visible_exists m
  obtain ⟨K, tube, k⟩ := (v.regular m).tube (precinct_open i)
  have c := R.refRay.ray.see_cont m v.inside
  refine ⟨fun p => R.Visible i p ∧ see i (R.u.r p) ∈ interior K,
    (v.nhds m).and (c (isOpen_interior.mem_nhds k)), ?_⟩
  intro I u v a b hv
  have h : R.Shelter i K I := by
    refine ⟨tube, exposed a b (fun _ z => (hv _ z).1), ?_⟩
    intro p t ht wt
    obtain ⟨_, z, w⟩ := a.between b ht
    rw [wt.unique w]
    exact (hv _ z).2
  exact h.through a b

lemma tracks_proof : R.Tracks where
  state w := R.all_close w
  clock {p t} w := by
    have r : Run (fun t => R.v.affine t - R.u.affine t)
        (fun t => tick (R.v.r t) - tick (R.u.r t)) :=
      R.test.mono fun h => h.clock.sub R.refRay.clock
    obtain ⟨s, hs, le⟩ := r.witness R.when_launch.active w.active
    obtain ⟨_, ws⟩ := When.exists_of hs
    have rate := near_gap (R.tick_of ws (R.all_close ws))
      (ws.map (R.refRay.ray.tick_cont W.background))
    have launchZero : Near (𝓝 (R.u.affine (level R.x))) (R.v.affine (level R.y)) := by
      rw [R.refRay.affine_zero]
      exact (Near.const _).congr (R.test.mono fun h => h.affine_zero.symm)
    have init := near_gap launchZero (R.when_launch.map R.refRay.clock.cont)
    apply near_sub (w.map R.refRay.clock.cont)
    simp only [Function.comp_apply] at rate
    vgrow! [le, rate, init]

end Study

public theorem trackAPI [CurvatureAPI] : TrackAPI where
  tracks R := R.tracks_proof

end Track

/-! ## Jacobi convergence via the corrected system -/

section Follow
open scoped SmoothBranching.Ultra.VPrice

variable {I : Leg}

/-- Compare v (test) and w (bounded reference) by velocities
p₀,q₀ paying their residuals. We allow the test residual cost
to grow at most linearly with the size of the path. -/
lemma Trend.compare {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v w p q p₀ q₀ : Hy (ℝ → E)}
    (hv : Trend I v p) (hw : Trend I w q) (cp : Over I p₀) (cq : Over I q₀)
    (len : I.len ≲ 1) (init : ‖v I.a - w I.a‖ ≺ 1)
    (bw : ∀ t : Hy ℝ, I.Has t → ‖w t‖ ≲ 1)
    (growth : ∀ t : Hy ℝ, I.Has t → ‖p₀ t - q₀ t‖ ≲ ‖v t - w t‖)
    (ev : ∀ R : Hy ℝ, 1 ≲ R → (∀ t : Hy ℝ, I.Has t → ‖v t‖ ≲ R) →
      Cumul I Budget.base R (fun t => p t - p₀ t))
    (ew : Cumul I Budget.base 1 (fun t => q t - q₀ t)) :
    ‖v I.b - w I.b‖ ≺ 1 := by
  obtain ⟨s, hs, m⟩ := hv.cont.max
  let R : Hy ℝ := 1 + ‖v s‖
  have lo : 1 ≲ R := by unfold R; vgrow []
  have bv (t : Hy ℝ) (ht : I.Has t) : ‖v t‖ ≲ R := by
    have e := (m.and ht.ev).mono fun hh => hh.1 _ hh.2
    unfold R; vgrow [e]
  have big := Budget.bound_base.mpr lo
  have res := (ev R lo bv).sub (ew.weaken big)
  have est (t : Hy ℝ) (ht : I.Has t) : ‖v t - w t‖ ≺ R := by
    have sub := Leg.part I.left ht
    refine (((hv.sub hw).mono sub).gronwall (sub.len.trans len) ((cp.sub cq).mono sub)
      (fun _ hu => growth _ (sub.has hu)) ?_
      ((Budget.strict_base.mpr init).trans_bound big)).strict
    exact (res.mono sub).eq fun _ _ => .of_forall (sub_sub_sub_comm ..)
  have fin : R ≲ 1 := by
    have e : ‖v s - w s‖ ≺ 1 + ‖v s‖ := est _ hs
    unfold R; vgrow! [e, bw _ hs]
  ugrow [fin, est _ I.right]

variable [Freq] {L : Lab} {b : Hy Arc}

/-- Background oscillator evaluated in actual ray state. -/
abbrev drift (L : Lab) (b : Arc) (t : ℝ) :=
  gen (b.lap t) (L.T (b.z t))

/-- Displacement and corrected momentum pair. -/
abbrev pair (L : Lab) [UIdx] (b : Arc) (t : ℝ) : Duo :=
  (b.D t, L.y b t)

namespace Cruise
variable (h : Cruise L I b)
include h

lemma drift_over {v : Hy (ℝ → Duo)} (hv : Over I v) :
    Over I (fun t => drift L b t (v t)) := by
  have f : Ev (ContinuousOn (drift L b) I.dom) :=
    (h.lap_slow.cont.ev.and h.T_over.ev).mono fun hh => gen_cont hh.1 hh.2
  exact (f.and hv.ev).mono fun hh => hh.1.clm_apply hh.2

lemma drift_bound {t : Hy ℝ} (ht : I.Has t) (v : Hy Duo) :
    ‖drift L b t v‖ ≲ ‖v‖ := by
  simp only [drift, gen_apply]
  mvgrow [h.lap_order ht, h.T_bound ht]

lemma drift_growth {t : Hy ℝ} (ht : I.Has t) (v w : Hy Duo) :
    ‖drift L b t v - drift L b t w‖ ≲ ‖v - w‖ := by
  simpa only [map_sub] using h.drift_bound ht (v - w)

lemma residual (id : L.Identified) (R : Hy ℝ) (lo : 1 ≲ R)
    (bv : ∀ t : Hy ℝ, I.Has t → ‖pair L b t‖ ≲ R) :
    Cumul I Budget.base R (fun t =>
      (L.dx b t, L.dy b t) - drift L b t (pair L b t)) := by
  obtain ⟨sx, sy⟩ : Slow I subpow R b.D ∧ Slow I subpow R (L.y b) := by
    unfold pair at bv
    apply h.slow
    · exact fun t ht => by vgrow [bv t ht]
    · exact fun t ht => by vgrow [bv t ht]
  have nz := lo.nz (.of_forall one_ne_zero)
  have s := h.S_cumul h.resolution
  have f := h.F_cumul id h.resolution
  have x := (s.mm sx nz).neg.mul_by h.lap_slow
  have y := ((f.mm sx nz).neg.add (s.mm sy nz)).mul_by h.lap_slow
  have m := (x.prod y).base
  simp only [one_mul] at m
  apply m.eq
  intro t _
  apply Ev.of_forall
  intro i
  simp only [Lab.dx, Lab.dy, drift, gen_apply, pair, Function.comp_apply,
    Prod.mk_sub_mk, ← smul_sub, sub_mul]
  congr 2 <;> abel

end Cruise

variable {Y : Mfd 3} [Pack Y] {W : World Y} {i j : Disk Y}

namespace Study
variable (R : Study W)

abbrev guide (t : ℝ) : Duo := (R.u.D t, R.u.P t)
abbrev guiding (t : ℝ) :=
  gen (tick (R.u.r t)) (tide W.g (R.u.r t)) (R.guide t)

lemma guide_rate : Rate band R.guide R.guiding := R.refRay.jacobi.rate

/-- Pair tracking at a point, in this panel. -/
def Echo (i : Disk Y) (p : ℝ) (t : Hy ℝ) : Prop :=
  Near (𝓝 (R.guide p)) (pair (W.lab i) (view i R.v) t)

variable [CurvatureAPI]

lemma guiding_cont : ContinuousOn R.guiding band :=
  (gen_cont (R.refRay.ray.tick_cont W.background) (R.refRay.ray.tide_cont W.background)).clm_apply
    R.guide_rate.cont

variable [TrackAPI] {R} {p q : ℝ} {t : Hy ℝ}

lemma guiding_near (v : R.Visible i p) (w : When p t) :
    Near (𝓝 (R.guiding p))
      (drift (W.lab i) (view i R.v) t (R.guide t)) := by
  have n := R.see_test w v.inside
  have reg := v.regular w.mem
  have nl := n.map_nhds reg.lap_cd.continuousAt
  have nf := n.map_nhds (reg.tidal_cd (W.ready i).reg).continuousAt
  have ng := w.map R.guide_rate.cont
  unfold guiding
  rw [v.inside.tick, R.refRay.ray.see_tide W.background w.mem v.inside]
  simp only [drift, gen_apply]
  exact (nl.smul ng.snd).prodMk (nl.smul (nf.mul ng.fst).neg)

lemma echo_more [IdentifyAPI] (e : R.Exposed i I)
    (a : When p I.a) (b : When q I.b)
    (ep : R.Echo i p I.a) : R.Echo i q I.b := by
  have h := e.cruise
  have v := h.dx.prod h.dy
  have r : Trend I R.guide R.guiding :=
    e.sub.mono fun sub => R.guide_rate.mono sub
  have cq := h.drift_over r.cont
  apply near_sub (b.map R.guide_rate.cont)
  refine v.compare r (h.drift_over v.cont) cq h.len
    (near_gap ep (a.map R.guide_rate.cont)) ?_ (fun _ ht => h.drift_growth ht _ _)
    (h.residual (W.identified i)) ?_
  · intro t ht
    obtain ⟨_, w, -⟩ := e ht
    exact near_finite (w.map R.guide_rate.cont)
  · have c : Over I R.guiding := e.sub.mono fun sub => R.guiding_cont.mono sub
    apply Cumul.of_point (c.sub cq)
    intro t ht
    obtain ⟨_, w, vis⟩ := e ht
    have gap := near_gap (w.map R.guiding_cont) (guiding_near vis w)
    ugrow [gap, h.len]

/-! ### Overlap of local correctors -/

omit [CurvatureAPI] [TrackAPI] in
lemma freeze_short {v w : Hy (ℝ → Screen)}
    (r : Trend I v w) (d : Short I.len)
    (c : Cumul I subpow I.len v)
    (b : ∀ t : Hy ℝ, I.Has t → ‖w t‖ ≲ₛ 1) :
    ‖v I.a‖ ≺ₛ 1 := by
  have osc : Cumul I subpow I.len (fun t => v t - v I.a) := by
    apply Cumul.of_point (c.cont.sub (.const _))
    intro t ht
    have m : ‖v t - v I.a‖ ≺ₛ 1 :=
      r.strict (fun s hs => by ugrow [d.tiny, b s hs]) ht I.left
    ugrow [m, d.nz]
  have small := (c.sub osc).integral
  simp only [sub_sub_cancel, intervalIntegral.integral_const, norm_smul] at small
  change ‖I.len‖ * ‖v I.a‖ ≺ₛ I.len at small
  ugrow [small]

abbrev tail (R : Study W) (i : Disk Y) : Hy (ℝ → Screen) :=
  (W.lab i).rest (view i R.v)

abbrev common (R : Study W) : Hy (ℝ → Screen) :=
  fun t => tick (R.v.r t) • tide W.a (R.v.r t)

lemma dcoef (e : R.Exposed i I) :
    Trend I (R.coef i) (fun t => R.common t + R.tail i t) := by
  apply e.cruise.dS.eq
  intro t ht
  filter_upwards [e.active ht, e.inside ht, W.actual, R.test] with j ht m hg v
  dsimp only [common]
  rw [m.tick, v.ray.see_tide hg ht m]
  rfl

lemma overlap_leg (e : R.Exposed i I) (f : R.Exposed j I) (d : Short I.len) :
    ‖R.coef i I.a - R.coef j I.a‖ ≺ₛ 1 := by
  have r : Trend I (fun t => R.coef i t - R.coef j t)
      (fun t => R.tail i t - R.tail j t) :=
    ((dcoef e).sub (dcoef f)).eq fun _ _ => .of_forall (add_sub_add_left_eq_sub ..)
  exact freeze_short (v := fun t => R.coef i t - R.coef j t) r d
    ((e.cruise.S_cumul d.resolution).sub (f.cruise.S_cumul d.resolution))
    (fun _ ht => (e.cruise.rest_bound ht).norm_sub (f.cruise.rest_bound ht))

lemma overlap (a : R.Visible i p) (b : R.Visible j p) (w : When p t) :
    ‖R.coef i t - R.coef j t‖ ≺ₛ 1 := by
  obtain ⟨_, d, hp⟩ := short_exists
  obtain ⟨s, ws, eq⟩ := w.advance hp d.small
  have h : Short (s-t) := d.of_same (by ugrow [eq])
  exact overlap_leg (I := ⟨t,s⟩) (a.exposed w ws) (b.exposed w ws) h

lemma Echo.change_panel (a : R.Visible i p) (b : R.Visible j p) (w : When p t)
    (e : R.Echo i p t) : R.Echo j p t := by
  change Near (𝓝 (R.guide p)) (R.v.D t, R.mom i t) at e
  refine e.fst.prodMk (near_sub e.snd ?_)
  change ‖R.mom j t - R.mom i t‖ ≺ 1
  have bd : ‖R.v.D t‖ ≲ 1 := near_finite e.fst
  simp only [mom, add_sub_add_left_eq_sub, ← sub_mul]
  mvgrow [bd, overlap b a w]

variable (R)

def Echoes (p : ℝ) (t : Hy ℝ) : Prop :=
  ∀ i : Disk Y, R.Visible i p → R.Echo i p t

omit [CurvatureAPI] [TrackAPI] in
lemma echoes_launch : R.Echoes (level R.x) (level R.y) := by
  intro i _
  unfold Echo guide
  rw [R.refRay.D_zero, R.refRay.P_one]
  apply (Near.const _).congr
  filter_upwards [R.test] with j v
  simp only [pair, Lab.y, view, v.D_zero, v.P_one, mul_zero, add_zero]

variable [IdentifyAPI]

lemma echoes (w : When p t) : R.Echoes p t := by
  refine When.propagate R.Echoes R.when_launch R.echoes_launch ?_ w
  intro x m
  obtain ⟨i, v⟩ := R.visible_exists m
  refine ⟨_, v.nhds m, ?_⟩
  intro I u y a b vis eu j vj
  exact Echo.change_panel (vis _ right_mem_uIcc) vj b
    (echo_more (exposed a b vis) a b (eu _ (vis _ left_mem_uIcc)))

lemma follows_proof : R.Follows where
  D w := by
    obtain ⟨i, v⟩ := R.visible_exists w.mem
    exact Near.fst (R.echoes w i v)
  P v w := Near.snd (R.echoes w _ v)

end Study

omit [Freq] in
public theorem followAPI [CurvatureAPI] [TrackAPI] [IdentifyAPI] : FollowAPI where
  follows R := R.follows_proof

end Follow

/-! ## Expansion and shear sampling -/

section Sample
open SmoothBranching.Extensions

private lemma shear_alg (m s : Screen) (hs : s.IsSymm) (tz : s.trace = 0) :
    shearNormSq (m - s) = shearNormSq m + (s * s).trace - ((s * m).trace + (s * m).trace) := by
  have e : tf (m - s) = tf m - s := by
    unfold tf; rw [Matrix.trace_sub, tz, sub_zero, sub_right_comm]
  have x : (s * tf m).trace = (s * m).trace := by
    unfold tf
    rw [mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_smul, tz,
      smul_zero, sub_zero]
  have y : ((tf m)ᵀ * s).trace = (s * m).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, hs.eq, Matrix.transpose_transpose, x]
  unfold shearNormSq
  rw [e, Matrix.transpose_sub, hs.eq, sub_mul, mul_sub, mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, x, y]
  abel

private lemma trace_cont : Continuous (Matrix.trace : Screen → ℝ) :=
  continuous_id.matrix_trace

private lemma shear_cont : Continuous shearNormSq := by
  have c : Continuous tf :=
    continuous_id.sub ((trace_cont.div_const 2).smul continuous_const)
  exact (c.matrix_transpose.mul c).matrix_trace

private lemma ratio_cd (x : Duo) (nz : x.1.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : Duo => p.2 * p.1⁻¹) x :=
  contDiffAt_snd.matrix_mul (contDiffAt_fst.matrix_inv nz)

variable {I : Leg}

lemma Cumul.trace {B : Budget} {T : Hy ℝ} {v : Hy (ℝ → Screen)}
    (h : Cumul I B T v) :
    Cumul I B T (fun t => (v t).trace) :=
  h.clm ⟨Matrix.traceLinearMap _ ℝ ℝ, trace_cont⟩

section

variable {B : Budget}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Slow.prod {p : Hy (ℝ → E)} {q : Hy (ℝ → F)}
    (h : Slow I B 1 p) (g : Slow I B 1 q) : Slow I B 1 (fun t => (p t, q t)) := by
  obtain ⟨v, hv, b⟩ := h.velocity
  obtain ⟨w, hw, c⟩ := g.velocity
  refine ⟨?_, _, hv.prod hw, ?_⟩
  · intro t ht; vgrow [h.val ht, g.val ht]
  · intro t ht; vgrow [b t ht, c t ht]

lemma Slow.map_near {p : Hy (ℝ → E)} {f : E → F} {x : E} (h : Slow I B 1 p)
    (cd : ContDiffAt ℝ ∞ f x) (n : ∀ t : Hy ℝ, I.Has t → Near (𝓝 x) (p t)) :
    Slow I B 1 (f ∘ p) := by
  obtain ⟨v, hv, b⟩ := h.velocity
  refine ⟨fun ht => B.of_bound (near_finite ((n _ ht).map_nhds cd.continuousAt)),
    _, hv.map (L := fun t => fderiv ℝ f (p t)) ?_, ?_⟩
  · intro t ht
    have c := cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    exact ((n t ht).mem (c.eventually (by decide))).mono fun hy =>
      ((show ContDiffAt ℝ 1 f (p t) from hy).differentiableAt one_ne_zero).hasFDerivAt
  · intro t ht
    vgrow [cd_deriv (n t ht) cd, b t ht]

end

variable {f w a : Hy (ℝ → ℝ)} {z : ℝ}

/-- Extract an actual weighted average from the cumulative estimate. -/
private lemma ratio_avg (rate : Trend I a w) (cw : Over I w)
    (scale : I.len ≲ a I.b - a I.a)
    (h : Cumul I Budget.base I.len (fun t => f t - w t * z)) :
    Near (𝓝 z) ((∫ t in I.a..I.b, f t) / (a I.b - a I.a)) := by
  have nz := scale.nz h.nz
  have e : Ev ((∫ t in I.a..I.b, f t) / (a I.b - a I.a) - z =
      (∫ t in I.a..I.b, f t - w t * z) / (a I.b - a I.a)) := by
    filter_upwards [rate.integral cw, cw.ev, h.cont.ev, nz] with i eq c d n
    have cm : ContinuousOn (fun t => w t * z) I.dom := c.mul continuousOn_const
    have cf : ContinuousOn f I.dom :=
      (d.add cm).congr (fun _ _ => (sub_add_cancel ..).symm)
    rw [intervalIntegral.integral_sub cf.intervalIntegrable cm.intervalIntegrable,
      intervalIntegral.integral_mul_const, eq, sub_div, mul_div_cancel_left₀ _ n]
  apply near_sub (Near.const z)
  ugrow [h.integral.strict, e, nz, scale]

variable [Freq] {Y : Mfd 3} [Pack Y] {W : World Y} {i : Disk Y}

namespace Study
variable (R : Study W)
variable {p : ℝ} {s t : Hy ℝ}

/-- Shear plus target focusing in the reference. -/
def target (p : ℝ) : ℝ := R.u.shearSq p + focusing W.g (R.u.r p)

/-- Corrected deformation in the trial. -/
def adjusted (i : Disk Y) : Hy (ℝ → Screen) :=
  fun t => R.mom i t * (R.v.D t)⁻¹

/-- Affine increments in a trial are comparable with slice-time increments.
In particular this lets us reflect Short. -/
lemma affine_diff [TrackAPI] (m : Ev (s ∈ band)) (n : Ev (t ∈ band)) :
    R.v.affine t - R.v.affine s ≐ t - s := by
  obtain ⟨u, hu⟩ := ev_exists.mp
    (((R.test.and m).and n).mono fun hh =>
      hh.1.1.clock.scalar_mvt (convex_Icc ..) hh.1.2 hh.2)
  obtain ⟨_, w⟩ := When.exists_of hu.left
  have o := near_unit (R.tick_test w) (R.refRay.ray.tick_ne W.background w.mem)
  have e := hu.right
  simp only [Function.comp_apply] at e
  ugrow [o, e]

variable [FollowAPI]

lemma deform_eq (i : Disk Y) (w : When p t) (nz : R.u.det p ≠ 0) :
    Ev (R.v.deform t = R.adjusted i t - R.coef i t) := by
  filter_upwards [R.det_nz w nz] with j d
  have m := Matrix.mul_nonsing_inv (R.v.D t) (isUnit_iff_ne_zero.mpr d)
  dsimp only [Pencil.deform, adjusted, mom]
  rw [add_mul, mul_assoc, m, mul_one, add_sub_cancel_right]

lemma Visible.adjusted_near {R : Study W} (v : R.Visible i p)
    (w : When p t) (nz : R.u.det p ≠ 0) :
    Near (𝓝 (R.u.deform p)) (R.adjusted i t) :=
  ((R.follows.D w).prodMk (R.follows.P v w)).map_nhds
    (ratio_cd (R.u.D p, R.u.P p) nz).continuousAt

variable [TrackAPI]

lemma expansion_near (w : When p t) (nz : R.u.det p ≠ 0) :
    Near (𝓝 (R.u.expansion p)) (R.v.expansion t) := by
  obtain ⟨i, v⟩ := R.visible_exists w.mem
  apply ((v.adjusted_near w nz).map_nhds trace_cont.continuousAt).congr
  filter_upwards [R.deform_eq i w nz, (v.coef_good w).right.right] with j e tz
  rw [Pencil.expansion, e, Matrix.trace_sub, tz, sub_zero]

/-- Proxy measuring shear plus focusing, using adjusted variables. -/
def proxy (i : Disk Y) : Hy (ℝ → ℝ) :=
  fun t => shearNormSq (R.adjusted i t) + ((W.lab i).T (see i (R.v.r t))).trace

variable [CurvatureAPI]

lemma Visible.proxy_near {R : Study W} (v : R.Visible i p)
    (w : When p t) (nz : R.u.det p ≠ 0) :
    Near (𝓝 (R.target p)) (R.proxy i t) := by
  have nt := (R.see_test w v.inside).map_nhds
    ((v.regular w.mem).tidal_cd (W.ready i).reg).continuousAt
  have ray := R.refRay.ray
  unfold target
  rw [← focus W.background (ray.level_mem w.mem) (ray.valid _ w.mem),
      ray.see_tide W.background w.mem v.inside]
  exact ((v.adjusted_near w nz).map_nhds shear_cont.continuousAt).add
    (nt.map_nhds trace_cont.continuousAt)

/-- For a trial in the background family the proxy is exact. -/
lemma target_bg (R : Study W.bg) (w : When p t) (nz : R.u.det p ≠ 0) :
    Near (𝓝 (R.target p)) (R.v.shearSq t + focusing W.g (R.v.r t)) := by
  obtain ⟨i, v⟩ := R.visible_exists w.mem
  apply (v.proxy_near w nz).congr
  filter_upwards [R.test, w.active, R.inside_test w v.inside] with j h m n
  have ray : Ray W.g band R.v.r := h.ray
  have e : R.adjusted i t = R.v.deform t := by
    have z : R.coef i t = 0 := rfl
    simp [adjusted, mom, Pencil.deform, z]
  dsimp only [proxy]
  rw [e, ← focus W.background (ray.level_mem m) (ray.valid _ m),
      ray.see_tide W.background m n]
  rfl

abbrev diff (i : Disk Y) : Hy (ℝ → ℝ) :=
  fun t => ((W.lab i).F (see i (R.v.r t)) - (W.lab i).T (see i (R.v.r t))).trace

abbrev crossTerm (i : Disk Y) : Hy (ℝ → ℝ) :=
  fun t => (R.coef i t * R.adjusted i t).trace

omit [TrackAPI] [FollowAPI] in
lemma vacuum_trace (vac : W.Vacuum) {z : Hy State} (h : Site (precinct i) (formula W.a i) z) :
    Ev (((W.lab i).F z).trace = (W.S i z * W.S i z).trace) := by
  have met : Ev (Coord.IsMetricAt ∞ (formula W.a i) z.1) := ((W.lab i).metric h).left
  filter_upwards [vac i, met, h.point.mem (precinct_open i), h.valid,
    (W.ready i).correct.smooth h] with j r m hx hv sm
  change (force (formula W.a i) (W.S i) z).trace = _
  rw [force, Matrix.trace_add, Matrix.trace_sub, sm.2.2.2,
      trace_tidal (m.of_le (by decide)) hv, r _ hx]
  simp [bil]

private lemma proxy_error (vac : W.Vacuum) (v : R.Visible i p)
    (w : When p t) (nz : R.u.det p ≠ 0) :
    Ev (R.v.shearSq t = R.proxy i t + R.diff i t - (R.crossTerm i t + R.crossTerm i t)) := by
  have e : Ev (((W.lab i).F (see i (R.v.r t))).trace = (R.coef i t * R.coef i t).trace) :=
    vacuum_trace vac (v.site w)
  filter_upwards [e, v.coef_good w, R.deform_eq i w nz] with j e g d
  dsimp only [Pencil.shearSq, proxy, diff, crossTerm]
  rw [d, shear_alg _ _ g.2.1 g.2.2, Matrix.trace_sub, e]
  abel

variable [IdentifyAPI]

private lemma sample_leg (vac : W.Vacuum)
    (a : When p I.a) (b : When p I.b) (nz : R.u.det p ≠ 0) (d : Short I.len) :
    Near (𝓝 (R.target p)) (R.v.shearAvg I.a I.b) := by
  obtain ⟨i, v⟩ := R.visible_exists a.mem
  have e := v.exposed a b
  have h := e.cruise
  have w {t : Hy ℝ} (ht : I.Has t) : When p t := by
    simpa using a.between b ht
  let l : Hy (ℝ → ℝ) := (view i R.v).lap
  have slow : Slow I subpow 1 (R.adjusted i) := by
    have hs := h.slow
      (fun _ ht => subpow.of_bound (near_finite (R.follows.D (w ht))))
      (fun _ ht => subpow.of_bound (near_finite (R.follows.P v (w ht))))
    exact (hs.1.prod hs.2).map_near (ratio_cd (R.u.D p, R.u.P p) nz)
      (fun _ ht => (R.follows.D (w ht)).prodMk (R.follows.P v (w ht)))
  have cs : Cumul I subpow I.len (R.coef i) := h.S_cumul d.resolution
  have err : Cumul I subpow I.len (R.diff i) :=
    (h.F_cumul (W.identified i) d.resolution).trace
  have cross : Cumul I subpow I.len (R.crossTerm i) :=
    (cs.mm_one slow).trace
  have proxy_c : Over I (R.proxy i) := by
    have top : Over I (fun t => shearNormSq (R.adjusted i t)) :=
      slow.cont.ev.mono fun c => shear_cont.comp_continuousOn c
    exact (top.ev.and h.T_over.ev).mono fun hh =>
      hh.1.add (trace_cont.comp_continuousOn hh.2)
  have prox : Cumul I Budget.base I.len (fun t => l t * (R.proxy i t - R.target p)) := by
    have cl : Over I l := h.lap_slow.cont
    refine .of_point (cl.mul (proxy_c.sub (.const _))) ?_
    intro t ht
    have n := near_gap (v.proxy_near (w ht) nz) (.const _)
    have bd : l t ≲ 1 := (h.lap_order ht).1
    ugrow [n, bd, d.nz]
  have err₂ : Cumul I Budget.base I.len
      (fun t => l t * (R.diff i t - (R.crossTerm i t + R.crossTerm i t))) :=
    ((err.sub (cross.add cross)).mul_by h.lap_slow).base
  refine ratio_avg (a := R.v.affine) (w := l)
    (f := fun t => tick (R.v.r t) * R.v.shearSq t)
    h.clock h.lap_slow.cont (R.affine_diff a.active b.active).2 ?_
  refine (prox.add err₂).eq ?_
  intro t ht
  filter_upwards [e.inside ht, R.proxy_error vac v (w ht) nz] with j m g
  have tick_eq : tick (R.v.r t) = l t := m.tick
  rw [tick_eq, g]
  ring

lemma sample (vac : W.Vacuum) : R.Samples :=
  fun {_ _ _} w nz m d => R.sample_leg (I := ⟨_, _⟩) vac w (w.offset m d.small) nz d

end Study

end Sample

/-! ## Transfer to finite optical tests -/

section Compare
open SmoothBranching.Ultra.Extensions

variable {Y : Mfd 3} [Pack Y]

private lemma app {p q : Hy Prop} (f : Ev (p → q)) (h : Ev p) : Ev q := h.mp f

local infixl:55 " ⊛ " => app

private lemma ev_finite {α : Type} [Finite α] {p : Hy (α → Prop)}
    (h : ∀ i, Ev (p i)) : Ev (∀ i, p i) :=
  eventually_all.mpr h

open SmoothBranching.Stat.Freq (N)

lemma tol_pos (k : ℕ) : 0 < tol k := by unfold tol; positivity

lemma meets {E : Type} [NormedAddCommGroup E] {p : E} {x y : Hy E}
    (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y) {k : ℕ} :
    Ev (‖x - y‖ ≤ tol k) :=
  ((near_zero_iff.mpr (near_gap hx hy)).ev_lt (.const _) (tol_pos k)).mono fun h => h.le

lemma meets_real {p : ℝ} {x y : Hy ℝ}
    (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y) {k : ℕ} :
    Ev (|x - y| ≤ tol k) :=
  meets hx hy

section
variable [Freq] {k : ℕ}

lemma short_rpow {δ : Hy ℝ} (h : Ev (δ ∈ Icc (tol k) (1/8))) :
    Short (N⁻¹ ^ (1-δ)) := by
  have a := Freq.huge
  have w : Ev (N ^ (tol k - 1) ≤ N⁻¹ ^ (1-δ) ∧ N⁻¹ ^ (1-δ) ≤ N ^ (-0.75 : ℝ)) := by
    filter_upwards [a.one_lt, a.pos, h] with i ge pos hh
    rw [Real.inv_rpow pos.le, ← Real.rpow_neg pos.le]
    exact ⟨Real.rpow_le_rpow_of_exponent_le ge.le (by linarith only [hh.1]),
      Real.rpow_le_rpow_of_exponent_le ge.le (by linarith only [hh.2])⟩
  have strict : N⁻¹ ≺ₛ N ^ (tol k - 1) := by
    simp only [← Real.rpow_neg_one]
    apply (a.rpow_lt_rpow (.const _) (.const _)).mpr
    exact .of_forall (by intro i; linarith only [tol_pos k])
  have nn := a.rpow_pos (tol k - 1)
  constructor
  · exact strict.trans_bound (.of_le (nn.mono fun h => h.le) w.left)
  · exact .of_le ((nn.and w).mono fun hh => hh.1.le.trans hh.2.1) w.right

variable {W : World Y}

/-- Two studies sharing a reference pencil; the second
has background as its trial metric too. -/
structure Twin (W : World Y) where
  A : Study W
  y : Hy (StateOn Y)
  v : Hy (Pencil Y)
  test : Ev (Shoots W.g y v)
  launch : Looks A.x y

namespace Twin

variable (T : Twin W)

def B : Study W.bg :=
  ⟨_, _, T.A.refRay, _, _, T.test, T.launch⟩

variable [TrackAPI]

lemma times {s t : Hy ℝ} (h : Ev (Paired T.v T.A.v s t)) :
    ∃ p, When p s ∧ When p t := by
  obtain ⟨p, a⟩ := When.exists_of (h.mono fun h => h.left)
  obtain ⟨q, b⟩ := When.exists_of (h.mono fun h => h.right)
  suffices p = q from ⟨_, a, this.symm ▸ b⟩
  rcases ev_or.mp (h.mono fun h => h.sync) with e | e
  · exact a.near.eq_of_eq b.near e
  · have f : T.A.u.affine p = T.A.u.affine q :=
      (T.B.tracks.clock a).eq_of_eq (T.A.tracks.clock b) e
    rcases T.A.refRay.affine W.background with m | m
    · exact m.injOn a.mem b.mem f
    · exact m.injOn a.mem b.mem f

lemma clock {s t : Hy ℝ} (h : Ev (Paired T.v T.A.v s t)) :
    Ev (|T.A.v.affine t - T.v.affine s| ≤ tol k) := by
  obtain ⟨_, a, b⟩ := T.times h
  exact meets_real (T.A.tracks.clock b) (T.B.tracks.clock a)

lemma track {s t : Hy ℝ} (h : Ev (Paired T.v T.A.v s t))
    (i : Disk Y) (m : Ev (Inside i (T.v.r s))) (l : Ev ((see i (T.v.r s)).1 ∈ core i)) :
    Ev (Inside i (T.A.v.r t) ∧ ‖see i (T.A.v.r t) - see i (T.v.r s)‖ ≤ tol k) := by
  obtain ⟨p, a, b⟩ := T.times h
  have in0 : Inside i (T.A.u.r p) := by
    obtain ⟨x, mx, nx⟩ := (compact_core i).exists_near l
    have xt := (box_iff.mp (core_box mx)).2
    have n := nx.map_nhds ((panel i).continuousAt_symm xt)
    have e : (panel i).symm x = (T.A.u.r p).event :=
      n.eq_of_eq (T.B.tracks.state a).event (m.mono fun m => (panel i).left_inv m)
    unfold Inside
    rw [← e]
    exact (panel i).map_target xt
  exact (T.A.inside_test b in0).and (meets (T.A.see_test b in0) (T.B.see_test a in0))

variable [FollowAPI]

lemma safe {s t : Hy ℝ} (h : Ev (Paired T.v T.A.v s t)) (m : Ev (tol k ≤ |T.v.det s|)) :
    ∃ p, When p s ∧ When p t ∧ T.A.u.det p ≠ 0 := by
  obtain ⟨p, a, b⟩ := T.times h
  have d : tol k ≤ |T.A.u.det p| :=
    (Near.const _).le (T.B.det_near a).norm m
  exact ⟨_, a, b, abs_pos.mp (lt_of_lt_of_le (tol_pos k) d)⟩

variable [CurvatureAPI] [IdentifyAPI]

lemma shear (vac : W.Vacuum)
    {s t t' δ : Hy ℝ} (h : Ev (Paired T.v T.A.v s t)) (m : Ev (tol k ≤ |T.v.det s|))
    (mt : Ev (t' ∈ band)) (hδ : Ev (δ ∈ Icc (tol k) (1/8)))
    (e : Ev (T.A.v.affine t' - T.A.v.affine t = N⁻¹ ^ (1-δ))) :
    Ev ((∀ l ∈ uIcc t t', T.A.v.det l ≠ 0) ∧
      |T.A.v.shearAvg t t' - (T.v.shearSq s + focusing W.g (T.v.r s))| ≤ tol k) := by
  obtain ⟨p, a, b, nz⟩ := T.safe h m
  have d : Short (t'-t) :=
    (short_rpow hδ).of_same (by ugrow [e, T.A.affine_diff b.active mt])
  refine Ev.and ?_ (meets_real (T.A.sample vac b nz mt d) (T.B.target_bg a nz))
  have b' := b.offset mt d.small
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => T.A.det_nz ?_ nz
  simpa using b.between (I := ⟨t,t'⟩) b' hu

lemma comparison [CountAPI] (vac : W.Vacuum) (k : ℕ) :
    Ev (Comparison W.g T.v T.A.v N⁻¹ k) := by
  have h := Ev.of_forall (Comparison.mk (g := W.g) (u := T.v) (v := T.A.v) (h := N⁻¹) (k := k))
  refine h ⊛ ?_ ⊛ ?_ ⊛ ?_ ⊛ ?_ ⊛ ?_ ⊛ ?_
  all_goals refine ev_forall.mpr fun _ => ev_forall.mpr fun _ => ?_
  · exact ev_imp.mpr fun p => T.clock p
  · exact ev_imp.mpr fun p => ev_finite fun i => ev_imp.mpr fun m =>
      ev_imp.mpr (T.track p i m)
  · refine ev_imp.mpr fun p => ?_
    obtain ⟨_, a, b⟩ := T.times p
    exact meets (T.A.follows.D b) (T.B.follows.D a)
  · refine ev_imp.mpr fun p => ev_imp.mpr fun m => ?_
    obtain ⟨_, a, b, nz⟩ := T.safe p m
    exact (T.A.det_nz b nz).and
      (meets_real (T.A.expansion_near b nz) (T.B.expansion_near a nz))
  · exact ev_imp.mpr fun p => ev_imp.mpr fun m =>
      ev_forall.mpr fun _ => ev_imp.mpr fun mt =>
        ev_forall.mpr fun _ => ev_imp.mpr fun d =>
          ev_imp.mpr (T.shear vac p m mt d)
  · refine ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun p => ev_imp.mpr fun p' => ev_imp.mpr fun m => ev_imp.mpr fun m' => ?_
    obtain ⟨_, a, b, nz⟩ := T.safe p m
    obtain ⟨_, a', b', nz'⟩ := T.safe p' m'
    filter_upwards [CountAPI.counts T.A b b' nz nz', CountAPI.counts T.B a a' nz nz']
      with i h j
    exact h.trans j.symm

end Twin

/-- A bounded test launch tending to a standard one. Both in the actual
and background families it converges to the same state. -/
lemma World.looks_launch (W : World Y) {i : Disk Y} {p : X} {F : Mat 4 4}
    {x : Hy X} {A : Hy (Mat 4 4)} (m : p ∈ core i) (hx : Ev (x ∈ core i))
    (np : Near (𝓝 p) x) (nf : Near (𝓝 F) A) :
    Looks (launch W.g i p F) (launch W.a i x A) := by
  have here := core_precinct m
  have ng := (W.lab i).actual_near here np (hx.mono fun h => (core_precinct h).1)
  have c := mounted_cd (F := F) ((W.ready i).reg _ here).2
  exact Looks.of_here (precinct_target here.2)
    (np.prodMk ((ng.prodMk nf).map_nhds c.continuousAt))

end

variable [CurvatureAPI] [CountAPI]

lemma sweeps {g : MetricField Y} (hg : OnStage g) : Sweeps g where
  ray _ ht hv := shoots_exists hg ht hv
  launchable m v := shoots_launch hg (core_box m) v
  affine h := h.affine hg
  finite h := CountAPI.finite hg h

variable [TrackAPI] [IdentifyAPI] [FollowAPI]

lemma World.agrees [Freq] (W : World Y) (vac : W.Vacuum) (k : ℕ) :
    Ev (Agrees W.g W.a N⁻¹ k) := by
  have h := Ev.of_forall (Agrees.mk (g := W.g) (a := W.a) (h := N⁻¹) (k := k))
  refine h ⊛ Ev.of_forall (sweeps W.background) ⊛ (W.actual.mono fun hg => sweeps hg) ⊛
    ev_finite fun i => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun m => ev_imp.mpr fun f => ev_imp.mpr fun bd =>
        ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun u => ev_imp.mpr fun v => ?_
  obtain ⟨_, m₀, np⟩ := (compact_core i).exists_near m
  obtain ⟨_, nf⟩ := exists_near_of_norm_le bd
  have f₀ := frame_limit (.const _) nf f
  obtain ⟨_, ref⟩ := shoots_launch W.background (core_box m₀) f₀
  let R : Study W := ⟨_, _, ref, _, _, v, W.looks_launch m₀ m np nf⟩
  let T : Twin W := ⟨R, _, _, u, W.bg.looks_launch m₀ m np nf⟩
  exact T.comparison vac k

public theorem agreesAPI : AgreesAPI where
  agrees := by
    intro Y pack freq g a bg ac sc cor
    choose S c using cor
    let W : World Y :=
      ⟨g, a, S, bg, ac, fun i =>
        ⟨(sc i).op, (sc i).background, (sc i).smooth, fun h => (sc i).close h, c i⟩⟩
    exact W.agrees (fun i => (sc i).vacuum)

end Compare

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Optic.trackAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Optic.followAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Optic.agreesAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
