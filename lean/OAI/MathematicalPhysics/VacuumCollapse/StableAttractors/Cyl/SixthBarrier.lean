module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.Deriv.Slope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalNormal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic

-- internal

/-!
# The horizon as an achronal barrier

In each cylinder separately, with its ordinary future direction.
Use the **signed** gap, `s.sign * gap h x`. In forward time:

* Chronology takes nonpositive signed gap to strictly negative
  (`barrier_ch_on`); thus in particular the horizon is achronal.
* The causal relation preserves nonpositive, and negative,
  signed gap (`barrier_le_on`, `barrier_strict_on`).
* Returning ray segments must be generators (`barrier_segment_on`).

All these only require a horizon for a time interval containing
the times in question. Proof idea in each case: if there's even
a weak crossing from nonpositive to nonnegative, the path would
have to stay on the horizon (pinning). This uses

* for straight timelike segments, the strict negative derivative
  at points on the horizon (and this also contradicts pinning);
* for causal paths, chronological push-up near such points.

Finally, for a global horizon, causally related points on the
horizon have corresponding angles (`barrier_angle`). Here we
also use `GoodSide.chord` (normal patches + causality).

See horizon dynamics, V B2–3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

public section
noncomputable section

open Ray

open Set Filter Topology

variable {s : Side} {g : GField} {h : Horizon} {I : Set ℝ}
  {x y : X 4} {a b : ℝ} {z : Phase 3}

/-- Interior endpoints, causal but non-chronological: there is a ray segment
joining them, with unit incoming frequency. -/
lemma GoodSide.chord (h : GoodSide 2 s g)
    (hx : rad x < 1) (hy : rad y < 1) (hne : x ≠ y)
    (hxy : (spacetime g).Le x y) (hn : ¬ Ch g x y) :
    ∃ p : X 3, len p = 1 ∧
      Segment g (x 0) (y 0) (X.tail x, p) (tube 1) ∧
      event (y 0) (flow g 0 (x 0) (y 0) (X.tail x, p)) = y := /-impl-/ by
  let S := spacetime g
  have hs : S.Regular 2 := h.regular
  have hk : (1 : ℕ∞) ≤ 2 := by norm_num
  have hc := hs.of_le hk
  obtain ⟨v, hv, ht, e⟩ := ST.Le.exists_light_interior hxy hs (h.gated hk)
    ((interior_spacetime g).mpr hx) ((interior_spacetime g).mpr hy)
    (fun lt => hn ((ch_iff hc).mpr lt)) hne
  let f : ℝ → X 4 := S.shoot x v
  let w := S.shootVel x v
  have sub := ST.time_mono ht
  have a := (hs.geodesic_shoot x v).mono sub
  have geod : Coord.Geodesic g f w (uIcc 0 1) :=
    (ST.geodesic_coord hc (fun p hp => ((h.good p hp).of_le hk).metricAt) a.maps).mp a
  have along : ∀ u ∈ uIcc (0 : ℝ) 1,
      ∃ d, AlongAt g 0 (fun t => f t 0) (fun t => state g (f t) (w t)) d (uIcc 0 1) u := by
    intro u hu
    have ll : Lightlike (g (f u)) dtCov (w u) := hs.shoot_lightlike (sub hu) hv
    refine ⟨_, alongAt_of_geodesic (m := 0) (h.good _ (a.maps hu)) geod hu
      (by rw [ll.1, neg_zero]) ?_⟩
    simpa [dtCov] using ll.2
  have hz := segment_along along (D := tube 1)
    (fun t ht => by rw [event_state]; exact a.maps ht)
  have hit := (flow_along along).2
  have start : f 0 = x := ST.shoot_zero hxy.left v
  change f 1 = y at e
  rw [start, e] at hz hit
  let z := state g x (w 0)
  refine ⟨(dir z).2, ?_, hz.to_dir, ?_⟩
  · exact len_ang (len_pos.mp hz.flows.freq_start)
  · change event _ (flow _ _ _ _ (dir (state g x (w 0)))) = _
    rw [hz.flows.flow_dir]
    change event _ (flow _ _ _ _ (state g x (w 0))) = _
    rw [hit, event_state]

/-! ## Chronological barrier -/

namespace IsHorizon

-- begin internal

open SignType (sign)

private lemma at_zero {k : ℕ∞} (hh : IsHorizon k s g I h) (ix : x 0 ∈ I) (e : gap h x = 0) :
    rad x ∈ Ioo 0 1 :=
  ⟨lt_trans (by norm_num) (hh.rad_mem ix e).1, (hh.rad_mem ix e).2.trans (by norm_num)⟩

private lemma near_sign (hh : IsHorizon 1 s g I h) (ix : x 0 ∈ I) (ne : gap h x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y 0 ∈ I → sign (s.sign * gap h y) = sign (s.sign * gap h x) := by
  simp only [sign_mul]
  suffices q : ∀ᶠ y in 𝓝 x, y 0 ∈ I → sign (gap h y) = sign (gap h x) from
    q.mono fun _ e i => by rw [e i]
  rcases lt_or_ge (rad x) 0.24 with lt | p
  · filter_upwards [(continuous_rad.tendsto x).eventually (gt_mem_nhds lt)] with y hy iy
    unfold gap
    rw [sign_neg (sub_neg.mpr (lt_trans hy (hh.range y iy).1)),
      sign_neg (sub_neg.mpr (lt.trans (hh.range x ix).1))]
  · have c := (hh.reg_gap ix (lt_of_lt_of_le (by norm_num) p)).continuousAt
    rcases ne.lt_or_gt with n | p
    · exact (c.eventually (gt_mem_nhds n)).mono fun _ h _ => (sign_neg h).trans (sign_neg n).symm
    · exact (c.eventually (lt_mem_nhds p)).mono fun _ h _ => (sign_pos h).trans (sign_pos p).symm

/-- For a would-be crossing from signed gap ≤0 to ≥0, if near every zero the
gap only crosses in the opposite direction, then it must be zero throughout. -/
private lemma pin (hh : IsHorizon 1 s g I h) {p : ℝ → X 4}
    (cont : ContinuousOn p (Icc a b)) (time : ∀ t ∈ Icc a b, p t 0 ∈ I)
    (ha : s.sign * gap h (p a) ≤ 0) (hb : 0 ≤ s.sign * gap h (p b))
    (cross : ∀ t ∈ Icc a b, gap h (p t) = 0 → ∀ᶠ u in 𝓝[Icc a b] t,
      (u ≤ t → 0 ≤ s.sign * gap h (p u)) ∧ (t ≤ u → s.sign * gap h (p u) ≤ 0)) :
    ∀ t ∈ Icc a b, gap h (p t) = 0 := by
  let f t := sign (s.sign * gap h (p t))
  have anti : AntitoneOn f (Icc a b) := by
    intro x hx y hy le
    have sub := Icc_subset_Icc hx.1 hy.2
    refine ST.propagate_rel (fun t u => f u ≤ f t) le
      (fun _ _ _ _ _ e g => g.trans e) fun t ht => ?_
    refine Eventually.filter_mono (nhdsWithin_mono t sub) ?_
    by_cases e : gap h (p t) = 0
    · rw [show f t = 0 by simp only [f, e, mul_zero, sign_zero]]
      simpa only [f, sign_nonneg_iff, sign_nonpos_iff] using cross t (sub ht) e
    · filter_upwards [(cont t (sub ht)).eventually (hh.near_sign (time t (sub ht)) e),
        self_mem_nhdsWithin] with u eq hu
      exact ⟨fun _ => (eq (time u hu)).ge, fun _ => (eq (time u hu)).le⟩
  intro t ht
  have le := ht.1.trans ht.2
  have z : f t = 0 := le_antisymm
    ((anti ⟨le_rfl, le⟩ ht ht.1).trans (sign_nonpos_iff.mpr ha))
    ((sign_nonneg_iff.mpr hb).trans (anti ht ⟨le, le_rfl⟩ ht.2))
  exact (mul_eq_zero.mp (sign_eq_zero_iff.mp z)).resolve_left s.sign_ne

private lemma not_const_zero {f : ℝ → ℝ} {t d : ℝ} {K : Set ℝ}
    (df : HasDerivAt f d t) (neg : d < 0) (ht : t ∈ K) (hK : UniqueDiffOn ℝ K)
    (z : ∀ u ∈ K, f u = 0) : False :=
  neg.ne (UniqueDiffWithinAt.eq_deriv K (hK t ht) df.hasDerivWithinAt
    ((hasDerivWithinAt_const t K 0).congr z (z t ht)))

private lemma crosses {f : ℝ → ℝ} {t d : ℝ} (df : HasDerivAt f d t) (neg : d < 0)
    (e : f t = 0) :
    ∀ᶠ u in 𝓝 t, (u ≤ t → 0 ≤ f u) ∧ (t ≤ u → f u ≤ 0) := by
  have ev := df.tendsto_slope.eventually (gt_mem_nhds neg)
  filter_upwards [eventually_nhdsWithin_iff.mp ev] with u hu
  rcases eq_or_ne u t with rfl | ne
  · simp [e]
  have n : slope f t u < 0 := hu ne
  rw [slope_def_field, e, sub_zero] at n
  constructor
  · exact fun le => le_of_not_gt fun h =>
      n.not_ge (div_nonneg_of_nonpos h.le (sub_nonpos.mpr le))
  · exact fun le => le_of_not_gt fun h => n.not_ge (div_nonneg h.le (sub_nonneg.mpr le))

private lemma dgap (hh : IsHorizon 1 s g I h)
    {p : ℝ → X 4} {v : X 4} {t : ℝ} (it : p t 0 ∈ I) (e : gap h (p t) = 0)
    (d : HasDerivAt p v t) :
    HasDerivAt (fun u => s.sign * gap h (p u)) (s.sign * fderiv ℝ (gap h) (p t) v) t :=
  (((hh.reg_gap it (hh.at_zero it e).1).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t d).const_mul _

private lemma signed_deriv (hh : IsHorizon 1 s g I h) (ix : x 0 ∈ I) (p : 0 < rad x)
    (o : Temporal (g x)) (v : X 4) :
    s.sign * fderiv ℝ (gap h) x v = (g x).bil v ((g x).inv.mv (normal s h x)) := by
  rw [hh.fderiv_gap le_rfl ix p, o.isMetric.bil_inv_mv_right, dotProduct_comm]
  exact s.sign_cancel _

private lemma step (hh : IsHorizon 1 s g I h)
    (hg : ∀ p ∈ tube 1, p 0 ∈ I → Temporal (g p))
    (a : Step g x y) (hi : Icc (x 0) (y 0) ⊆ I)
    (hx : s.sign * gap h x ≤ 0) :
    s.sign * gap h y < 0 := by
  let p (t : ℝ) := x + t • (y-x)
  have dp (t) : HasDerivAt p (y-x) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have time (t) (ht : t ∈ Icc (0 : ℝ) 1) : p t 0 ∈ I := by
    have inc := sub_nonneg.mpr (Ch.time (Relation.TransGen.single a)).le
    exact hi ⟨le_add_of_nonneg_right (mul_nonneg ht.1 inc),
      le_sub_iff_add_le'.mp (mul_le_of_le_one_left inc ht.2)⟩
  have neg (t) (ht : t ∈ Icc (0 : ℝ) 1) (e : gap h (p t) = 0) :
      s.sign * fderiv ℝ (gap h) (p t) (y-x) < 0 := by
    have it := time t ht
    obtain ⟨lo, hi⟩ := hh.at_zero it e
    have o := hg (p t) hi.le it
    rw [hh.signed_deriv it lo o]
    have light := hh.null _ it e
    exact o.bil_neg (a.time t ht) light.future light.ne
  by_contra! hy
  have z := hh.pin (fun t _ => (dp t).continuousAt.continuousWithinAt) time
    (by simpa only [p, zero_smul, add_zero] using hx)
    (by simpa only [p, one_smul, add_sub_cancel] using hy) fun t ht e =>
      (crosses (hh.dgap (time t ht) e (dp t)) (neg t ht e)
        (mul_eq_zero_of_right _ e)).filter_mono nhdsWithin_le_nhds
  have ht : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  exact not_const_zero (hh.dgap (time 0 ht) (z 0 ht) (dp 0)) (neg 0 ht (z 0 ht))
    ht (uniqueDiffOn_Icc zero_lt_one) (fun u hu => mul_eq_zero_of_right _ (z u hu))

-- end internal

/-- Chronological barrier. Only pointwise Lorentz/temporal hypothesis needed:
`Ch` is defined directly via straight-segment tests. -/
lemma barrier_ch_on (hh : IsHorizon 1 s g I h)
    (hg : ∀ p ∈ tube 1, p 0 ∈ I → Temporal (g p))
    (hxy : Ch g x y) (hi : Icc (x 0) (y 0) ⊆ I)
    (hx : s.sign * gap h x ≤ 0) :
    s.sign * gap h y < 0 := /-impl-/ by
  induction hxy with
  | single a => exact hh.step hg a hi hx
  | tail a b ih =>
    have ab := (Ch.time a).le
    have bc := (Ch.time (Relation.TransGen.single b)).le
    exact hh.step hg b ((Icc_subset_Icc ab le_rfl).trans hi)
      (ih ((Icc_subset_Icc le_rfl bc).trans hi)).le

/-! ## Causal barrier -/

-- begin internal

private lemma pinned (hh : IsHorizon 1 s g I h)
    (hg : GoodSide 1 s g)
    {p : ℝ → X 4} (hp : (spacetime g).Causal p (Icc a b))
    (hi : Icc (p a 0) (p b 0) ⊆ I)
    (ha : s.sign * gap h (p a) ≤ 0) (hb : 0 ≤ s.sign * gap h (p b)) :
    ∀ t ∈ Icc a b, gap h (p t) = 0 := by
  have r := hg.regular
  have xz {t} (ht : t ∈ Icc a b) := hp.le ht.1 (Icc_subset_Icc le_rfl ht.2)
  have zy {t} (ht : t ∈ Icc a b) := hp.le ht.2 (Icc_subset_Icc ht.1 le_rfl)
  have time t ht := hi (show p t 0 ∈ Icc _ _ from
    ⟨time_spacetime r (xz ht), time_spacetime r (zy ht)⟩)
  refine hh.pin hp.cont time ha hb fun t ht e => ?_
  -- Near p t the gaps in fact have to vanish. For nearby non-endpoints,
  -- squeeze from both sides by chronological approximations.
  have lim := (hp.cont t ht).tendsto
  have avoid (x : X 4) : ∀ᶠ u in 𝓝[Icc a b] t, p u ≠ p t → p u ≠ x := by
    rcases eq_or_ne (p t) x with rfl | ne
    · exact Eventually.of_forall fun _ => id
    · exact (lim.eventually_ne ne).mono fun _ h _ => h
  filter_upwards [self_mem_nhdsWithin,
    lim.eventually ((continuous_rad.tendsto _).eventually
      (isOpen_Ioo.mem_nhds (hh.at_zero (time t ht) e))),
    avoid (p a), avoid (p b)] with u hu rad ua ub
  by_cases z : p u = p t
  · simp [z, e]
  have lo := strict_spacetime r (xz hu) (ua z).symm
  have up := strict_spacetime r (zy hu) (ub z)
  have bt : ∀ᶠ w in 𝓝[tube 1] (p u), w 0 ∈ Icc (p a 0) (p b 0) :=
    (continuous_apply 0).continuousWithinAt.tendsto.eventually (Icc_mem_nhds lo up)
  have c := (hh.reg_gap (time u hu) rad.1).continuousAt.const_mul s.sign
  have cv := (c.continuousWithinAt (s := tube 1)).tendsto
  have int := (interior_spacetime g).mpr rad.2
  have o : ∀ p ∈ tube 1, p 0 ∈ I → Temporal (g p) := fun p m _ => r.oriented p m
  constructor
  · intro _
    refine ge_of_tendsto_of_frequently cv (((r.freq_gt int).and_eventually bt).mono fun w h => ?_)
    have ch := ((ch_iff r).mpr h.1).trans_le hg le_rfl (zy hu)
    exact le_of_not_gt fun n =>
      (hh.barrier_ch_on o ch ((Icc_subset_Icc h.2.1 le_rfl).trans hi) n.le).not_ge hb
  · intro _
    refine le_of_tendsto_of_frequently cv (((r.freq_lt int).and_eventually bt).mono fun w h => ?_)
    have ch := le_trans_ch hg le_rfl (xz hu) ((ch_iff r).mpr h.1)
    exact (hh.barrier_ch_on o ch ((Icc_subset_Icc le_rfl h.2.2).trans hi) ha).le

-- end internal

lemma barrier_le_on (hh : IsHorizon 1 s g I h)
    (hg : GoodSide 1 s g)
    (hxy : (spacetime g).Le x y) (hi : Icc (x 0) (y 0) ⊆ I)
    (hx : s.sign * gap h x ≤ 0) :
    s.sign * gap h y ≤ 0 := /-impl-/ by
  by_contra! pos
  obtain ⟨p, hp, _, rfl, rfl⟩ := hxy
  exact pos.ne' (mul_eq_zero_of_right _ (hh.pinned hg hp hi hx pos.le 1 ⟨zero_le_one, le_rfl⟩))

lemma barrier_strict_on (hh : IsHorizon 1 s g I h)
    (hg : GoodSide 1 s g)
    (hxy : (spacetime g).Le x y) (hi : Icc (x 0) (y 0) ⊆ I)
    (hx : s.sign * gap h x < 0) :
    s.sign * gap h y < 0 := /-impl-/ by
  by_contra! pos
  obtain ⟨p, hp, _, rfl, rfl⟩ := hxy
  exact hx.ne (mul_eq_zero_of_right _ (hh.pinned hg hp hi hx.le pos 0 ⟨le_rfl, zero_le_one⟩))

/-! ## Returning rays -/

/-- Strict crossing derivative for non-generator null directions:
vanishing pairing with the normal would imply parallelism. -/
lemma barrier_transverse (hh : IsHorizon 1 s g I h)
    (hg : GoodSide 1 s g) (hz : z.2 ≠ 0) (hi : a ∈ I)
    (ha : gap h (event a z) = 0) (hb : (a, dir z) ∉ horSet s h) :
    s.sign * fderiv ℝ (gap h) (event a z) (X.cons 1 (rhs g 0 a z).1) < 0 := /-impl-/ by
  have ix : event a z 0 ∈ I := by rwa [event, X.cons_zero]
  obtain ⟨p, up⟩ := hh.at_zero ix ha
  have good := hg.good (event a z) up.le
  let G := g (event a z)
  have o : Temporal G := good.temporal
  have hr := (radicand_zero_pos o).mpr hz
  have eq : X.cons 1 (rhs g 0 a z).1 = clock G 0 z.2 • vel G 0 z.2 := by
    apply X.ext_tail
    · simp [clock_eq o, (vel_pos o hr).ne']
    · rw [X.tail_cons, X.tail_smul, rhs_eq (μ := 0) good contDiffAt_const hr]
      rfl
  rw [hh.signed_deriv ix p o, eq, Mat.bil_smul_left, smul_eq_mul]
  apply mul_neg_of_pos_of_neg (clock_pos o hr)
  have ll := lightlike_vel o hz
  have n := hh.null _ ix ha
  refine lt_of_le_of_ne (o.bil_nonpos ll.future n.future) fun zero => ?_
  obtain ⟨c, hc, e⟩ := o.bil_eq_zero ll.future n.future ll.ne zero
  have cp : 0 < c := lt_of_le_of_ne hc fun h => n.ne (e.trans (by rw [← h, zero_smul]))
  have m := congrArg G.mv e
  rw [Mat.mv_inv_mv o.lorentz.det, Mat.mv_smul, mv_vel o] at m
  have pos := hh.pos_eq ix ha
  rw [event, X.cons_zero, X.tail_cons] at pos
  have ne : z.1 ≠ 0 := by simpa [rad, event, len_pos] using p
  have lift : horLift s h a z.1 = dir z := by
    simp only [horLift, pos]
    change (_, ang (X.tail (normal s h (event a z)))) = _
    rw [m, X.tail_smul, ang_smul cp, cov, X.tail_cons]
    rfl
  exact hb (lift ▸ hh.lift_mem a ne)

/-- A ray segment starting at the horizon hits the horizon again iff
it was a generator. -/
lemma barrier_segment_on (hh : IsHorizon 2 s g I h)
    (hg : GoodSide 2 s g)
    (hz : Segment g a b z (tube 1)) (hne : a ≠ b) (hi : uIcc a b ⊆ I)
    (ha : gap h (event a z) = 0) :
    gap h (event b (dflow g a b z)) = 0 ↔ (a, dir z) ∈ horSet s h := /-impl-/ by
  have ai := hi left_mem_uIcc
  have i : event a z 0 ∈ I := by rwa [event, X.cons_zero]
  constructor
  · intro hb
    by_contra no
    have h1 := hh.of_le (by norm_num : (1 : ℕ∞) ≤ 2)
    have g1 := hg.of_le (by norm_num : (1 : ℕ∞) ≤ 2)
    have neg := h1.barrier_transverse g1 (len_pos.mp hz.flows.freq_start) ai ha no
    let f (t : ℝ) := event t (flow g 0 a t z)
    have e : f a = event a z := by simp only [f, Ray.flow_self]
    rw [← e] at ha neg
    have endpt {t} (ht : t = a ∨ t = b) : s.sign * gap h (f t) = 0 :=
      mul_eq_zero_of_right _ (ht.elim (· ▸ ha) (· ▸ hb))
    have time : ∀ t, f t 0 = t := fun _ => X.cons_zero _ _
    have zero := h1.pinned (p := f) g1 (causal_segment g1.regular hz)
      (by rw [time, time]; exact hi)
      (endpt (min_choice a b)).le (endpt (max_choice a b)).ge
    have df : HasDerivAt f (event 1 (rhs g 0 a z)) a := by
      have der := (hz.mono left_mem_uIcc).flows.hasDerivAt
      rw [Ray.flow_self] at der
      exact (X.consEquiv 3).hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk der.fst)
    exact not_const_zero (h1.dgap (by rwa [e]) ha df) neg left_mem_uIcc
      (uniqueDiffOn_uIcc hne) (fun u hu => mul_eq_zero_of_right _ (zero u hu))
  · rintro ⟨θ, ht, eq⟩
    obtain ⟨_, d, mem⟩ := hh.invariant le_rfl (fun x hx _ => hg.good x hx) hi
      (ne_zero_of_mem_shell ht)
    rw [← hz.flows.dflow_dir, (show dir z = _ from eq), d]
    exact hh.gap_lift (hi right_mem_uIcc) (ne_zero_of_mem_shell mem)

/-! ## For a global horizon -/

lemma barrier_ch (hh : IsHorizon 1 s g univ h)
    (hg : GoodSide 1 s g)
    (hxy : Ch g x y) (hx : s.sign * gap h x ≤ 0) :
    s.sign * gap h y < 0 := /-impl-/
  hh.barrier_ch_on (fun p m _ => (hg.good p m).temporal) hxy (subset_univ _) hx

lemma barrier_le (hh : IsHorizon 1 s g univ h)
    (hg : GoodSide 1 s g)
    (hxy : (spacetime g).Le x y)
    (hx : s.sign * gap h x ≤ 0) :
    s.sign * gap h y ≤ 0 := /-impl-/
  hh.barrier_le_on hg hxy (subset_univ _) hx

lemma barrier_strict (hh : IsHorizon 1 s g univ h)
    (hg : GoodSide 1 s g)
    (hxy : (spacetime g).Le x y)
    (hx : s.sign * gap h x < 0) :
    s.sign * gap h y < 0 := /-impl-/
  hh.barrier_strict_on hg hxy (subset_univ _) hx

lemma barrier_segment (hh : IsHorizon 2 s g univ h)
    (hg : GoodSide 2 s g)
    (hz : Segment g a b z (tube 1)) (hne : a ≠ b)
    (ha : gap h (event a z) = 0) :
    gap h (event b (dflow g a b z)) = 0 ↔ (a, dir z) ∈ horSet s h := /-impl-/
  hh.barrier_segment_on hg hz hne (subset_univ _) ha

/-- Causally related points on the horizon are on one generator. -/
lemma barrier_angle (hh : IsHorizon 2 s g univ h)
    (hg : GoodSide 2 s g)
    (hxy : (spacetime g).Le x y)
    (hx : gap h x = 0) (hy : gap h y = 0) :
    ang (X.tail y) = horFlow s g h (x 0) (y 0) (ang (X.tail x)) := /-impl-/ by
  have rx := hh.at_zero (mem_univ _) hx
  have ry := hh.at_zero (mem_univ _) hy
  rw [horFlow, hh.lift_ang]
  by_cases e : x = y
  · subst y
    exact (hh.flow_self (mem_univ _) (len_pos.mp rx.1)).symm
  have hk : (1 : ℕ∞) ≤ 2 := by norm_num
  have g1 := hg.of_le hk
  have no : ¬ Ch g x y := by
    intro lt
    have n := (hh.of_le hk).barrier_ch g1 lt (by simp [hx])
    simp [hy] at n
  obtain ⟨p, _, hz, w⟩ := hg.chord rx.2 ry.2 e hxy no
  let z : Phase 3 := (X.tail x, p)
  have w' : event (y 0) (dflow g (x 0) (y 0) z) = y := w
  have t := strict_spacetime g1.regular hxy e
  have mem := (hh.barrier_segment hg hz t.ne (by simpa [event, X.cons_tail] using hx)).mp
    (show gap h (event _ (dflow _ _ _ z)) = 0 by rw [w', hy])
  have lift : horLift s h (x 0) (X.tail x) = dir (X.tail x, p) :=
    hh.lift_eq (mem_univ _) mem
  have tail := congrArg X.tail w'
  rw [event, X.tail_cons] at tail
  rw [lift, hz.flows.dflow_dir, ← tail]

end IsHorizon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
