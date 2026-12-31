module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Profile
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Ratio
public import OAI.MathematicalPhysics.NewtonianGravity.Two.MassSpec
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Set Filter Real Auxiliary
open scoped Topology
variable {m : Wedge} {z : State} {D : Wall} {s t u v : ℝ}

/-! ## First return -/

lemma Track.H_lt (a : Track m) (hs : a.φ D t < m.theta D) :
    m.H D (a.Y D t / a.X D t) < m.Hstar D :=
  a.pos.strictMonoOn_H D (a.ratio_mem (a.clear_of_side hs.le))
    (a.pos.euler_slope_mem D) ((a.ratio_lt D t).mpr hs)

lemma Track.H_lower_lt (a : Track m) (D : Wall) (hi : m.Interior (a.Z t)) :
    m.H D 0 < m.H D (a.Y D t / a.X D t) := by
  have hr := a.ratio_mem (hi.not_contact D.other)
  exact a.pos.strictMonoOn_H D ⟨le_rfl, hr.1.trans_lt hr.2⟩ hr
    (div_pos (a.Y_pos (hi.not_contact D)) (a.X_pos D t))

lemma FromMinus.E (he : m.FromMinus z) (hz : m.Valid z) (D : Wall) (k : ℝ) :
    Tendsto (hz.track.E D k) atBot (𝓝 0) := by
  let a := hz.track
  have ha : Tendsto (a.φ D) atBot (𝓝 (m.theta D)) := by
    rw [← m.angle_euler D (-1)]
    exact ((m.continuous_angle D).tendsto _).comp he
  have hr : Tendsto a.R atBot atTop :=
    (he.R hz).congr fun t => (one_mul _).symm
  have hx : Tendsto (a.X D) atBot atTop := by
    have h := ((tendsto_pow_atTop (n := 2) (by decide)).comp hr).atTop_mul_pos
      (hz.pos.cos_theta_pos D) ((continuous_cos.tendsto _).comp ha)
    exact h.congr fun t => (a.X_eq D t).symm
  have hx' : Tendsto (a.X' D) atBot (𝓝 0) := he.X' hz D
  have hl := ((hx'.pow 2).div_const 2).sub ((tendsto_const_nhds (x := k)).div_atTop hx)
  rw [sub_zero, zero_pow (by decide), zero_div] at hl
  exact hl

private lemma endpoint_pos {f : ℝ → ℝ} (hl : Tendsto f atBot (𝓝 0))
    (hm : MonotoneOn f (Iic 0)) (ht : t ≤ 0) (hd : HasDerivAt f v t) (hp : 0 < v) :
    0 < f 0 := by
  obtain ⟨x, hx, hx'⟩ := ((left_lt hd hp).and
    (show ∀ᶠ x in 𝓝[<] t, x < t from eventually_mem_nhdsWithin)).exists
  apply lt_of_lt_of_le _ (hm ht self_mem_Iic ht)
  have hx0 := hx'.le.trans ht
  exact lt_of_le_of_lt (le_of_tendsto hl ((eventually_le_atBot x).mono
    fun y hy => hm (hy.trans hx0) hx0 hy)) hx

lemma FromMinus.force (he : m.FromMinus z) (hz : m.Valid z)
    (hs : ∀ x ≤ 0, m.angle D (m.flow z x) ≤ m.theta D)
    (hs' : ∀ x < 0, m.angle D (m.flow z x) < m.theta D) :
    hz.track.X' D 0 < 0 ∧ 0 < hz.track.E D (m.H D 0) 0 ∧
      hz.track.E D (m.Hstar D) 0 < 0 := by
  let a := hz.track
  have hc (x) (hx : x ≤ 0) := a.clear_of_side (hs x hx)
  have hv (x) (hx : x ≤ 0) : a.X' D x < 0 :=
    he.X'_neg hz (fun y hy => hc y (hy.trans hx))
  obtain ⟨t, ht, hi⟩ := hz.exists_interior (show (-1:ℝ) < 0 by est)
  have htt := ht.2.le
  have ht' := a.τ'_pos hi
  refine ⟨hv 0 le_rfl, ?_, ?_⟩
  · refine endpoint_pos (he.E hz D _) (a.mono_E0 ordConnected_Iic hc
      (fun x hx => (hv x hx).le)) htt (a.dE _ (hc t htt)) ?_
    est [ht', hv t htt, a.H_lower_lt D hi, a.X_pos D t]
  · let f := a.E D (m.Hstar D)
    have hl : Tendsto (-f) atBot (𝓝 0) := by
      have h := (he.E hz D (m.Hstar D)).neg
      rw [neg_zero] at h
      exact h
    have hm : MonotoneOn (-f) (Iic 0) := mono_deriv ordConnected_Iic fun x hx =>
      ⟨_, (a.dE _ (hc x hx)).neg, by
        est [a.τ'_nonneg x, hv x hx, a.H_le (hs x hx)]⟩
    refine neg_pos.mp (endpoint_pos hl hm htt (a.dE _ (hc t htt)).neg ?_)
    est [ht', hv t htt, a.H_lt (hs' t ht.2), a.X_pos D t]

/-! ## Splicing legs along the trajectory -/

lemma Valid.flow_sub (hz : m.Valid z) (s t : ℝ) :
    m.flow z t = m.flow (m.flow z s) (t - s) := by
  rw [← hz.flow_add, add_sub_cancel]

private lemma splice_pos (hz : m.Valid z) {y w : State} {P : State → Prop}
    (h : ∃ r : ℝ, 0 < r ∧ m.flow y r = w ∧ ∀ x ∈ Ioo 0 r, P (m.flow y x))
    (hs : m.flow z s = y) :
    ∃ t > s, m.flow z t = w ∧ ∀ x ∈ Ioo s t, P (m.flow z x) := by
  obtain ⟨r, hr, he, hp⟩ := h
  refine ⟨s+r, by est [hr], by rw [hz.flow_add, hs, he], fun x hx => ?_⟩
  rw [hz.flow_sub s, hs]
  exact hp _ ⟨by est [hx.1], by est [hx.2]⟩

private lemma splice_neg (hz : m.Valid z) {y w : State} {P : State → Prop}
    (hy : m.Valid y)
    (h : ∃ r : ℝ, 0 < r ∧ m.flow y r = w ∧ ∀ x ∈ Ioo 0 r, P (m.flow y x))
    (ht : m.flow z t = w) :
    ∃ s < t, m.flow z s = y ∧ ∀ x ∈ Ioo s t, P (m.flow z x) := by
  obtain ⟨r, hr, he, hp⟩ := h
  have hs : m.flow z (t-r) = y := by
    rw [sub_eq_add_neg, hz.flow_add, ht, ← he, hy.flow_neg]
  refine ⟨t-r, by est [hr], hs, fun x hx => ?_⟩
  rw [hz.flow_sub (t-r), hs]
  exact hp _ ⟨by est [hx.1], by est [hx.2]⟩

lemma Reaches.after {y : State} (h : m.Reaches D y v)
    (hz : m.Valid z) (hs : m.flow z s = y) :
    ∃ t > s, m.flow z t = m.launch D 0 v ∧
      ∀ x ∈ Ioo s t, m.Inbound D (m.flow z x) :=
  splice_pos hz h hs

lemma Leg.in_before (h : m.Leg D u v) (hz : m.Valid z) (hu : -1 < u)
    (ht : m.flow z t = m.launch D 0 v) :
    ∃ s < t, m.flow z s = m.cross D u ∧
      ∀ x ∈ Ioo s t, m.Inbound D (m.flow z x) :=
  splice_neg hz (hz.pos.running_cross D ⟨hu, h.mem.2⟩).toValid
    (h.reaches hz.pos hu) ht

lemma Leg.out_after (h : m.Leg D (-u) (-v)) (hz : m.Valid z) (hu : u < 1)
    (hs : m.flow z s = m.launch D 0 v) :
    ∃ t > s, m.flow z t = m.cross D.other u ∧
      ∀ x ∈ Ioo s t, m.Inbound D (m.flow z x).rev :=
  splice_pos hz (P := fun y => m.Inbound D y.rev) (h.outbound hz.pos hu) hs

lemma Leg.out_before (h : m.Leg D (-u) (-v)) (hz : m.Valid z) (hu : u < 1)
    (ht : m.flow z t = m.cross D.other u) :
    ∃ s < t, m.flow z s = m.launch D 0 v ∧
      ∀ x ∈ Ioo s t, m.Inbound D (m.flow z x).rev :=
  splice_neg hz (P := fun y => m.Inbound D y.rev) (hz.pos.valid_launch ..)
    (h.outbound hz.pos hu) ht

lemma FromMinus.of_flow (he : m.FromMinus (m.flow z t)) (hz : m.Valid z) :
    m.FromMinus z := by
  rw [← hz.flow_neg t]
  exact he.flow (hz.flow t) _

variable (e : EjectionSpec)
include e

lemma Valid.before_first (hz : m.Valid z) (ht : m.flow z t = m.cross D.other (m.first D)) :
    m.FromMinus z ∧
    ∃ s < t, m.flow z s = m.launch D 0 (m.tip D) ∧
      (∀ x < s, m.Inbound D (m.flow z x)) ∧
      ∀ x ∈ Ioo s t, m.Inbound D (m.flow z x).rev := by
  obtain ⟨s, hs, hl, ho⟩ :=
    (hz.pos.leg_threshold e D).out_before hz (hz.pos.first_mem e D).2 ht
  obtain ⟨he, hi⟩ := (hz.pos.leg_tip e D).minus
  rw [← hl] at he hi
  refine ⟨he.of_flow hz, s, hs, hl, fun x hx => ?_, ho⟩
  rw [hz.flow_sub s]
  exact hi _ (sub_neg.mpr hx)

omit e

/-! ## First advance -/

/-- The angle of advance. -/
@[expose] noncomputable def advance (u : ℝ) := arccos (-u)

lemma advance_neg (u : ℝ) : advance (-u) = π - advance u := arccos_neg _

lemma advance_minus : advance (-1) = 0 := by rw [advance, neg_neg, arccos_one]

lemma advance_nonneg (u : ℝ) : 0 ≤ advance u := arccos_nonneg _

lemma advance_le (u : ℝ) : advance u ≤ π := arccos_le_pi _

lemma advance_mono : StrictMonoOn advance (Icc (-1) 1) := by
  intro x hx y hy hxy
  exact strictAntiOn_arccos ⟨neg_le_neg hy.2, neg_le.mp hy.1⟩
    ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩ (neg_lt_neg hxy)

lemma Pos.first_geometry (hm : m.Pos) (D : Wall)
    (hl : m.d D < cos (advance u - m.theta D))
    (hh : cos (advance u - m.theta D) < cos (m.theta D)) :
    2 * m.theta D < advance u ∧
      advance u < m.theta D + π / 2 - m.theta D.other := by
  have hp := hm.theta_pos D
  have hq := (hm.theta_lt D).trans hm.alpha_lt
  have ha := advance_nonneg u
  have hi : |advance u - m.theta D| ∈ Icc 0 π :=
    ⟨abs_nonneg _, by est [hp, hq, ha, advance_le u]⟩
  rw [← cos_abs] at hl hh
  have hlo := (strictAntiOn_cos.lt_iff_gt hi ⟨hp.le, by est [hq, hp]⟩).mp hh
  have hj : π / 2 - m.theta D.other ∈ Icc 0 π :=
    ⟨by est [hm.theta_lt D.other, hm.alpha_lt], by est [hm.theta_pos D.other, pi_pos]⟩
  have hhi := (strictAntiOn_cos.lt_iff_gt hj hi).mp
    ((cos_pi_div_two_sub _).trans_lt ((hm.sin_lt_d D).trans hl))
  exact ⟨by est [hlo, ha], by est [hhi]⟩

lemma Pos.x'_cross (hm : m.Pos) (D : Wall) (hu : u ∈ Ioo (-1) 1) :
    m.x' D 1 (m.cross D.other u) = -(m.bStar * cos (advance u - m.theta D)) := by
  rw [(hm.running_cross D.other hu).x'_polar, v_cross, theta_cross, ang_theta,
    hm.w_cross, Wall.sgn_other, cos_sub, advance, sin_arccos, neg_sq,
    cos_arccos (neg_le_neg hu.2.le) (neg_le.mp hu.1.le)]
  est [D.sgn_sq]

include e

/-- Both bounds on the first velocity angle, in cosine form. -/
lemma Pos.first_cos (hm : m.Pos) (D : Wall) :
    let c := cos (advance (m.first D) - m.theta D)
    m.d D < c ∧ c < cos (m.theta D) := by
  intro c
  let z := m.cross D.other (m.first D)
  have hu := hm.first_mem e D
  have hz : m.Valid z := (hm.running_cross D.other hu).toValid
  obtain ⟨he, s, _, heq, hi, ho⟩ := hz.before_first e (m.flow_zero z)
  have hs' (x) (hx : x < 0) : m.angle D (m.flow z x) < m.theta D := by
    rcases lt_trichotomy x s with h | rfl | h
    · exact (hi x h).side
    · rw [heq, angle_launch]
      exact hm.theta_pos D
    · exact (ho x ⟨h, hx⟩).side
  have hs (x) (hx : x ≤ 0) : m.angle D (m.flow z x) ≤ m.theta D := by
    rcases hx.lt_or_eq with h | rfl
    · exact (hs' x h).le
    · rw [flow_zero]
      exact (m.angle_cross D _ _).le
  obtain ⟨hv, hl, hh⟩ := he.force hz hs hs'
  have hx : hz.track.X D 0 = cos (m.theta D) := by
    change m.X D 1 z 0 = _
    rw [X_zero, Wedge.x, theta_cross, ang_theta, one_pow, one_mul]
  have hx' : hz.track.X' D 0 = -(m.bStar * c) :=
    (m.X'_zero D 1 z).trans (hm.x'_cross D hu)
  rw [hx'] at hv
  have hc : 0 < c := by est [hv, hm.bStar_pos]
  rw [Track.E, hx, hx', neg_sq, mul_pow, hm.bStar_sq] at hl hh
  rw [hm.Hstar_eq] at hh
  have hp := hm.cos_theta_pos D
  have hp' := hm.star_pos
  constructor
  · est [hl, hm.d_sq D, hm.d_pos D, hc, hp, hp']
  · est [hh, hc, hp, hp']

lemma Pos.first_bounds (hm : m.Pos) (D : Wall) :
    2 * m.theta D < advance (m.first D) ∧
      advance (m.first D) < m.theta D + π / 2 - m.theta D.other :=
  hm.first_geometry D (hm.first_cos e D).1 (hm.first_cos e D).2

lemma Pos.second_start (hm : m.Pos) (D : Wall) :
    m.first D < -m.first D.other := by
  have ha := (hm.first_bounds e D).2
  have hb := (hm.first_bounds e D.other).2
  rw [Wall.other_other] at hb
  have hv := hm.first_mem e D.other
  apply (advance_mono.lt_iff_lt
    (Ioo_subset_Icc_self (hm.first_mem e D))
    ⟨neg_le_neg hv.2.le, neg_le.mp hv.1.le⟩).mp
  rw [advance_neg]
  est [ha, hb]

lemma Pos.passage_second (hm : m.Pos) (D : Wall) :
    m.Passage D.other (m.first D) (m.second D) :=
  hm.passage e ⟨(hm.first_mem e D).1.le, (hm.second_start e D).le⟩

lemma Pos.second_mem (hm : m.Pos) (D : Wall) :
    m.second D ∈ Ioo (-1) 1 :=
  ⟨(hm.passage_second e D).right_mem.1,
    ((hm.passage_second e D).complete_iff e hm).mpr (hm.second_start e D)⟩

omit e

/-! ## General advance via the scalar profile -/

lemma Profile.advance_gt {f : ℝ → ℝ} (hf : m.Profile D u v f) (hm : m.Pos)
    (hu : -1 ≤ u) (hv : v ≤ 1) :
    m.theta D / 2 < advance v - advance u := by
  let g := fun x => advance (f x) + x / 2
  have hg : ContinuousOn g (Icc 0 (m.theta D)) :=
    (continuous_arccos.comp_continuousOn hf.continuous.neg).add
      (continuous_id.div_const 2).continuousOn
  have ha : StrictAntiOn g (Icc 0 (m.theta D)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hg
    rw [interior_Icc]
    intro x hx
    have hl := hu.trans_lt (hf.bounds hx).1
    have hr := (hf.bounds hx).2.trans_le hv
    have hd : HasDerivAt g _ x :=
      ((hasDerivAt_arccos (neg_lt_neg hr).ne' (neg_lt.mp hl).ne).comp x
        (hf.deriv hx).neg).add ((hasDerivAt_id' x).div_const 2)
    have hi := m.ang_mem_Ioo D ⟨hx.1, hx.2.trans (hm.theta_lt D)⟩
    have hn : m.ang D x ≠ m.theta .A := fun he =>
      hx.2.ne ((m.ang_ang D x).symm.trans (by rw [he, ang_theta]))
    rw [hd.deriv, neg_sq]
    est [hl, hr, hm.star_lt hi hn, hm.star_pos]
  have hp := hm.theta_pos D
  have h := ha ⟨le_rfl, hp.le⟩ ⟨hp.le, le_rfl⟩ hp
  dsimp [g] at h
  rw [hf.euler, hf.wall] at h
  est [h]

lemma Leg.advance_gt (h : m.Leg D u v) (hm : m.Pos) (hv : v ≤ 1) :
    m.theta D / 2 < advance v - advance u := by
  obtain ⟨_, hf⟩ := h.profile hm
  exact hf.advance_gt hm h.mem.1 hv

lemma Passage.advance_gt (h : m.Passage D u v) (hm : m.Pos) :
    m.theta D < advance v - advance u := by
  have hv := h.right_mem.2
  obtain ⟨_, hi, ho⟩ := h
  have ha := hi.advance_gt hm ((neg_lt_neg_iff.mp (ho.lt hm)).le.trans hv)
  have hb := ho.advance_gt hm (neg_le.mp (hi.mem.1.trans (hi.lt hm).le))
  rw [advance_neg, advance_neg] at hb
  est [ha, hb]

/-- Any chain of passages has a bounded number of them. -/
lemma Pos.chain_bound (hm : m.Pos) (n : ℕ) (d : ℕ → Wall) (p : ℕ → ℝ)
    (h : ∀ i < n, m.Passage (d i) (p i) (p (i+1))) :
    n * min (m.theta .A) (m.theta .B) ≤ π := by
  let θ := min (m.theta .A) (m.theta .B)
  have ha (D : Wall) : θ ≤ m.theta D := by
    cases D
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine le_trans ?_ (advance_le (p n))
  change _ * θ ≤ _
  induction n with
  | zero => simpa using advance_nonneg (p 0)
  | succ n ih =>
    have hi := ih (fun i h' => h i (Nat.lt_succ_of_lt h'))
    rw [Nat.cast_succ]
    est [hi, ha (d n), (h n (Nat.lt_succ_self n)).advance_gt hm]

lemma Leg.scalar (h : m.Leg D u v) (hm : m.Pos) (hv : v ≤ 1) :
    ∃ f, m.ScalarLeg D (-1) f ∧ f (m.theta D) = u ∧ f 0 = v := by
  obtain ⟨f, hf⟩ := h.profile hm
  refine ⟨f, ⟨hf.continuous, ?_, ?_⟩, hf.euler, hf.wall⟩
  · intro x hx
    rcases hx.1.eq_or_lt with he | hl
    · rw [← he, hf.wall]
      exact ⟨h.mem.1.trans (h.lt hm).le, hv⟩
    rcases hx.2.eq_or_lt with he | hr
    · rw [he, hf.euler]
      exact ⟨h.mem.1, h.mem.2.le⟩
    obtain ⟨ha, hb⟩ := hf.bounds ⟨hl, hr⟩
    exact ⟨h.mem.1.trans ha.le, hb.le.trans hv⟩
  · intro x hx
    rw [neg_one_mul]
    exact hf.deriv hx

private lemma scalar_rev {f : ℝ → ℝ} (hf : m.ScalarLeg D (-1) f) :
    m.ScalarLeg D 1 (-f) := by
  refine ⟨hf.continuous.neg, ?_, ?_⟩
  · intro x hx
    obtain ⟨ha, hb⟩ := hf.bounds hx
    exact ⟨neg_le_neg hb, neg_le.mp ha⟩
  · intro x hx
    rw [Pi.neg_apply, neg_sq]
    exact (hf.deriv x hx).neg.congr_deriv (by est)

lemma Passage.scalar (h : m.Passage D u v) (hm : m.Pos) :
    m.ScalarRun D u v := by
  have hv := h.right_mem.2
  obtain ⟨_, hi, ho⟩ := h
  obtain ⟨f, hf, hfe, hf0⟩ := hi.scalar hm ((neg_lt_neg_iff.mp (ho.lt hm)).le.trans hv)
  obtain ⟨g, hg, hge, hg0⟩ := ho.scalar hm (neg_le.mp (hi.mem.1.trans (hi.lt hm).le))
  exact ⟨f, -g, hf, scalar_rev hg, hfe, by rw [hf0, Pi.neg_apply, hg0, neg_neg],
    by rw [Pi.neg_apply, hge, neg_neg]⟩

include e

/-- Further advance needed if at or below the threshold. -/
lemma Pos.before_threshold (hm : m.Pos) (hu : u ∈ Icc (-1) (-m.first D)) :
    2 * m.theta D < π - advance u := by
  have hv := hm.first_mem e D
  have hle := advance_mono.monotoneOn
    ⟨hu.1, hu.2.trans (neg_le.mp hv.1.le)⟩
    ⟨neg_le_neg hv.2.le, neg_le.mp hv.1.le⟩ hu.2
  rw [advance_neg] at hle
  est [hle, (hm.first_bounds e D).1]

/-! ## Large angle and compact tests -/

omit e

@[expose] def ExitTest (m : Wedge) (D : Wall) : Prop :=
  0 < m.first D + m.second D ∨
    (m.first D.other + m.second D.other < 0 ∧
      0 < m.second D + m.second D.other)

include e

lemma Pos.cross_sum (hm : m.Pos) (D : Wall) : m.first D < m.second D.other := by
  have h := hm.passage_second e D.other
  rw [Wall.other_other] at h
  exact ((hm.passage_first e D).lt_iff e hm h).mpr (hm.first_mem e D.other).1

lemma ExitTest.sum_pos (h : m.ExitTest D) (hm : m.Pos) :
    0 < m.second D + m.second D.other := by
  rcases h with h | h
  · est [h, hm.cross_sum e D]
  · exact h.2

lemma Pos.large_angle (hm : m.Pos) (ha : π ≤ 4 * m.theta D + m.theta D.other) :
    0 < m.first D + m.second D := by
  by_contra! h
  have hth := hm.before_threshold e (D := D)
    ⟨(hm.second_mem e D).1.le, by est [h]⟩
  est [hth, (hm.first_bounds e D).1, (hm.passage_second e D).advance_gt hm, ha]

variable (mass : Checks.Mass.Spec)
include mass

lemma Pos.test_region (hm : m.Pos) (hr : Checks.Mass.Region (m 0) (m 1) (m 2)) :
    m.ExitTest .A :=
  mass hm hr ((hm.passage_first e .A).scalar hm) ((hm.passage_second e .A).scalar hm)
    ((hm.passage_first e .B).scalar hm) ((hm.passage_second e .B).scalar hm)

lemma Ordered.exitTest (hm : m.Ordered)
    (h : 5 * m 0 ≤ m 1 ∨ m 2 ≤ 5 * m 0 ∨ π < 4 * m.theta .A + m.theta .B) :
    m.ExitTest .A := by
  rcases h with h | h | h
  · exact .inl (hm.pos.large_angle e (hm.pos.big_angle h hm.bc).le)
  · exact hm.pos.test_region e mass (Checks.Mass.region_of_ordered hm.ab hm.bc h)
  · exact .inl (hm.pos.large_angle e h.le)

lemma Ordered.sum_pos (hm : m.Ordered)
    (h : 5 * m 0 ≤ m 1 ∨ m 2 ≤ 5 * m 0 ∨ π < 4 * m.theta .A + m.theta .B) :
    0 < m.second .A + m.second .B :=
  (hm.exitTest e mass h).sum_pos e hm.pos

omit mass

/-! ## Itinerary up to the second return; exact parametrization of branches -/

lemma Pos.running_post (hm : m.Pos) (D : Wall) :
    m.Running (m.post D) :=
  hm.running_cross D (hm.second_mem e D)

lemma Pos.post_itinerary (hm : m.Pos) (D : Wall) :
    m.FromMinus (m.post D) ∧
      ∃ a b c, m.Itinerary D a b c ∧
        m.flow (m.post D) a = m.launch D 0 (m.tip D) ∧
        m.flow (m.post D) c = m.launch D.other 0 (m.inp D.other (m.first D)) := by
  have hz := (hm.running_post e D).toValid
  obtain ⟨hi, ho⟩ := (hm.passage_second e D).legs e hm
  have h0 : m.flow (m.post D) 0 = m.cross D.other.other (m.second D) := by
    rw [flow_zero, Wall.other_other]
    rfl
  obtain ⟨c, hc, hec, hoc⟩ := ho.out_before hz (hm.second_mem e D).2 h0
  obtain ⟨b, hb, heb, hic⟩ := hi.in_before hz (hm.first_mem e D).1 hec
  obtain ⟨he, a, ha, hea, hia, hoa⟩ := hz.before_first e heb
  refine ⟨he, a, b, c, ⟨ha, hb, hc, ?_, heb, ?_, hia, hoa, hic, hoc⟩, hea, hec⟩
  · rw [hea]; exact m.contact_launch ..
  · rw [hec]; exact m.contact_launch ..

lemma Pos.post_minus (hm : m.Pos) (D : Wall) : m.FromMinus (m.post D) :=
  (hm.post_itinerary e D).1

lemma Pos.itinerary (hm : m.Pos) (D : Wall) :
    ∃ a b c, m.Itinerary D a b c := by
  obtain ⟨_, a, b, c, h, _⟩ := hm.post_itinerary e D
  exact ⟨a, b, c, h⟩

lemma Pos.post_side (hm : m.Pos) (D : Wall) :
    ∀ᶠ t in atBot, m.angle D (m.flow (m.post D) t) < m.theta D := by
  obtain ⟨a, _, _, h⟩ := hm.itinerary e D
  exact (eventually_lt_atBot a).mono fun t ht => (h.in_a t ht).side

lemma Pos.post_mem (hm : m.Pos) (D : Wall) (ht : t ≤ 0) :
    (m.flow (m.post D) t).v ∈ Ioo (-1) 1 := by
  have hz := hm.running_post e D
  refine ⟨(hm.post_minus e D).v_lt hz t, (hz.strict.monotone ht).trans_lt ?_⟩
  rw [flow_zero]
  exact (hm.second_mem e D).2

lemma Valid.of_tip (hz : m.Valid z) (ht : m.flow z t = m.launch D 0 (m.tip D)) :
    ∃ s, z = m.flow (m.post D) s := by
  obtain ⟨_, a, _, _, _, h, _⟩ := hz.pos.post_itinerary e D
  refine ⟨a + -t, ?_⟩
  rw [(hz.pos.running_post e D).flow_add, h, ← ht, hz.flow_neg]

lemma FromMinus.branch (he : m.FromMinus z) (hz : m.Running z) :
    ∃ D t, z = m.flow (m.post D) t := by
  obtain ⟨D, _, ht⟩ := he.tip e hz
  exact ⟨D, hz.of_tip e ht⟩

lemma FromMinus.branch_of_side (he : m.FromMinus z) (hz : m.Running z)
    (hs : ∀ᶠ t in atBot, m.angle D (m.flow z t) < m.theta D) :
    ∃ t, z = m.flow (m.post D) t := by
  obtain ⟨_, ht⟩ := he.tip_of_side e hz hs
  exact hz.of_tip e ht

/-- The two post states represent precisely the two unstable branches. -/
lemma Pos.bijective_branches (hm : m.Pos) :
    BijOn (fun p : Wall × ℝ => m.flow (m.post p.1) p.2)
      univ {z | m.Running z ∧ m.FromMinus z} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨D, t⟩ -
    have hz := hm.running_post e D
    exact ⟨hz.flow t, (hm.post_minus e D).flow hz.toValid t⟩
  · rintro ⟨D, s⟩ - ⟨F, t⟩ - h
    change m.flow (m.post D) s = m.flow (m.post F) t at h
    rcases wall_cases D F with rfl | rfl
    · have he := (hm.running_post e _).strict.injective (congrArg State.v h)
      rw [he]
    · obtain ⟨x, hx, hx'⟩ :=
        (((tendsto_atBot_add_const_left _ s tendsto_id).eventually
          (hm.post_side e D)).and
        ((tendsto_atBot_add_const_left _ t tendsto_id).eventually
          (hm.post_side e D.other))).exists
      rw [(hm.running_post e D).flow_add, h, ← (hm.running_post e D.other).flow_add] at hx
      rw [angle] at hx hx'
      rw [ang_other, theta_other] at hx'
      exfalso
      est [hx, hx']
  · rintro z ⟨hz, he⟩
    obtain ⟨D, t, rfl⟩ := he.branch e hz
    exact ⟨(D, t), trivial, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
end

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Set Filter Real Auxiliary
open scoped Topology
variable {m : Wedge} {D : Wall} {z : State} {s t u v : ℝ}

namespace Auxiliary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def First (g : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ g t = 0 ∧ ∀ s ∈ Ioo 0 t, g s ≠ 0

private lemma First.unique {g : ℝ → ℝ} (hs : First g s) (ht : First g t) :
    s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact absurd hs.2.1 (ht.2.2 s ⟨hs.1, h⟩)
  · exact h
  · exact absurd ht.2.1 (hs.2.2 t ⟨ht.1, h⟩)

private lemma first_analytic {x : E} {f : E × ℝ → ℝ}
    (ha : ∀ s, AnalyticAt ℝ f (x, s))
    (hd : ∀ s, f (x, s) = 0 → ∃ u, HasDerivAt (fun r => f (x, r)) u s ∧ u ≠ 0)
    (hp : f (x, 0) = 0 → ∀ᶠ y in 𝓝 x, f (y, 0) = 0)
    (ht : First (fun s => f (x, s)) t) :
    ∃ τ, AnalyticAt ℝ τ x ∧ ∀ᶠ y in 𝓝 x, First (fun s => f (y, s)) (τ y) := by
  obtain ⟨_, hdt, hn⟩ := hd t ht.2.1
  obtain ⟨τ, he, hτ, hb⟩ := implicit (ha t) ht.2.1 hdt hn
  have hc : Tendsto τ (𝓝 x) (𝓝 t) := he ▸ hτ.continuousAt.tendsto
  have hloc : ∀ s ∈ Icc 0 t, ∀ᶠ p : E × ℝ in 𝓝 (x, s),
      p.2 ∈ Ioo 0 (τ p.1) → f (p.1, p.2) ≠ 0 := by
    intro s hs
    by_cases h : f (x, s) = 0
    · rcases hs.2.eq_or_lt with rfl | hst
      · exact hb.mono fun _ he hm heq => hm.2.ne (he.mp heq)
      have hs0 : s = 0 := hs.1.eq_or_lt.resolve_right
        (fun hs => ht.2.2 s ⟨hs, hst⟩ h) |>.symm
      subst s
      obtain ⟨_, hd, hn⟩ := hd _ h
      obtain ⟨_, _, _, hb⟩ := implicit (ha _) h hd hn
      have hfst := continuous_fst.tendsto (x, (0:ℝ))
      filter_upwards [hb, hfst.eventually (hp h),
        (hfst.prodMk_nhds tendsto_const_nhds).eventually hb] with p he h0 he0 hm heq
      exact hm.1.ne ((he0.mp h0).trans (he.mp heq).symm)
    · exact ((ha s).continuousAt.eventually_ne h).mono fun _ h _ => h
  obtain ⟨V, hop, hv, hev⟩ := tube_open isCompact_Icc
    (P := fun y s => s ∈ Ioo 0 (τ y) → f (y, s) ≠ 0) hloc
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hop.mem_nhds (hv ⟨ht.1.le, le_rfl⟩)))
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hev, hc.eventually (Ioo_mem_nhds ht.1 hr),
    (tendsto_id.prodMk_nhds hc).eventually hb] with y hy hm he
  refine ⟨hm.1, he.mpr rfl, fun s hs => hy s ?_ hs⟩
  rcases le_or_gt s t with h | h
  · exact hv ⟨hs.1.le, h⟩
  · exact hsub ⟨h, (hs.2.trans hm.2).le⟩

end Auxiliary

private def Returned (m : Wedge) (z : State) (u : ℝ) : Prop :=
  ∃ t, First (fun s => (m.flow z s).theta - m.theta .A) t ∧
    (m.flow z t).v = u

private lemma Reaches.returned (h : m.Reaches D z v) (hz : m.Valid z)
    (ho : m.Leg D (-u) (-v)) (hu : u < 1) :
    m.Returned z u := by
  obtain ⟨s, hs, hes, hi⟩ := h
  obtain ⟨t, ht, het, ho⟩ := ho.out_after hz hu hes
  have ha (x) (hx : x ∈ Ioo 0 t) : m.angle D (m.flow z x) < m.theta D := by
    rcases lt_trichotomy x s with h | rfl | h
    · exact (hi x ⟨hx.1, h⟩).side
    · rw [hes, angle_launch]; exact hz.pos.theta_pos D
    · exact (ho x ⟨h, hx.2⟩).side
  refine ⟨t, ⟨hs.trans ht, ?_, fun x hx he => ?_⟩, by rw [het, v_cross]⟩
  · simp only [het, theta_cross, sub_self]
  · exact (ha x hx).ne ((m.ang_eq_theta D _).mpr (sub_eq_zero.mp he))

private lemma analytic_return {Z : Wedge → State} {U : Wedge → ℝ}
    (hz : m.Running (Z m)) (ha : AnalyticAt ℝ Z m)
    (hp : (Z m).theta = m.theta .A → ∀ᶠ y in 𝓝 m, (Z y).theta = y.theta .A)
    (hr : ∀ᶠ y in 𝓝 m, y.Returned (Z y) (U y)) : AnalyticAt ℝ U m := by
  let Y (p : Wedge × ℝ) := p.1.flow (Z p.1) p.2
  let f (p : Wedge × ℝ) := (Y p).theta - p.1.theta .A
  have hY (s) : AnalyticAt ℝ Y (m, s) :=
    (hz.analyticAt_flow s).comp_of_eq (analyticAt_fst.prod
      ((ha.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd)) rfl
  have hf (s) : AnalyticAt ℝ f (m, s) :=
    ((State.analyticAt_theta _).comp (hY s)).sub
      ((hz.pos.analyticAt_theta .A).comp_of_eq analyticAt_fst rfl)
  have hd (s) (he : f (m, s) = 0) :
      ∃ u, HasDerivAt (fun t => f (m, t)) u s ∧ u ≠ 0 := by
    refine ⟨_, (hz.hasDerivAt_theta s).sub_const (m.theta .A), mul_ne_zero
      (State.slow_pos _).ne' (fun hn => ?_)⟩
    exact (hz.flow s).ne (State.ext (hz.flow s).zero (sub_eq_zero.mp he) rfl hn)
  have hp' : f (m, 0) = 0 → ∀ᶠ y in 𝓝 m, f (y, 0) = 0 := by
    simp only [f, Y, flow_zero, sub_eq_zero]
    exact hp
  obtain ⟨t, ht, _⟩ := hr.self_of_nhds
  obtain ⟨τ, ha, he⟩ := first_analytic hf hd hp' ht
  have hv : AnalyticAt ℝ (fun y => (Y (y, τ y)).v) m :=
    ((State.analyticAt_v _).comp (hY (τ m))).comp_of_eq (analyticAt_id.prod ha) rfl
  apply hv.congr
  filter_upwards [hr, he] with y hy he
  obtain ⟨t, ht, hv⟩ := hy
  rw [he.unique ht]
  exact hv

public lemma Pos.analytic_cross (hm : m.Pos) (D : Wall)
    {U : Wedge → ℝ} (ha : AnalyticAt ℝ U m) (hu : U m ∈ Ioo (-1) 1) :
    AnalyticAt ℝ (fun y : Wedge => y.cross D (U y)) m := by
  have hθ := hm.analyticAt_theta .A
  have hr := (hm.analyticAt_reg _).comp_of_eq (analyticAt_id.prod hθ) rfl
  have hs : AnalyticAt ℝ (fun y => √(1 - U y ^ 2)) m :=
    analytic_sqrt (analyticAt_const.sub (ha.pow _)) (by est [hu.1, hu.2])
  exact analyticAt_const.prod (hθ.prod (ha.prod (analyticAt_const.mul (hr.mul hs))))

variable (e : EjectionSpec)
include e

private lemma Initial.returned (h : m.Initial D z) :
    m.Returned z (m.first D) :=
  (h.reaches e).returned h.running.toValid
    (h.running.pos.leg_threshold e D) (h.running.pos.first_mem e D).2

public lemma Pos.analytic_first (hm : m.Pos) (D : Wall) :
    AnalyticAt ℝ (fun y : Wedge => y.first D) m := by
  obtain ⟨B, hb, hp⟩ := exists_signed_small e hm D .far
  let Z := fun y => arms.arm .far y 0 B
  have hι : AnalyticAt ℝ (fun y => (y, (0:ℝ), B)) m :=
    analyticAt_id.prod analyticAt_const
  have ha : AnalyticAt ℝ Z m := (e.analytic hb).comp_of_eq hι rfl
  have hi := initial_arm e hb hp
  refine analytic_return hi.running ha (fun he => ?_) ?_
  · exact absurd ((m.ang_eq_theta D _).mpr he) hi.start.side.ne
  · exact (hι.continuousAt.eventually (e.eventually_small hb)).mono
      fun _ hb => (initial_arm e hb hp).returned e

private lemma Pos.returned_second (hm : m.Pos) (D : Wall) :
    m.Returned (m.cross D.other (m.first D)) (m.second D) := by
  obtain ⟨_, hi, ho⟩ := hm.passage_second e D
  exact (hi.reaches hm (hm.first_mem e D).1).returned
    (hm.running_cross D.other (hm.first_mem e D)).toValid ho (hm.second_mem e D).2

public lemma Pos.analytic_second (hm : m.Pos) (D : Wall) :
    AnalyticAt ℝ (fun y : Wedge => y.second D) m :=
  analytic_return (Z := fun y => y.cross D.other (y.first D))
    (hm.running_cross D.other (hm.first_mem e D))
    (hm.analytic_cross D.other (hm.analytic_first e D) (hm.first_mem e D))
    (fun _ => Eventually.of_forall fun _ => rfl)
    (hm.eventually.mono fun _ hy => hy.returned_second e D)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

public theorem passageSpec (e : EjectionSpec) (mass : Checks.Mass.Spec) : PassageSpec where
  first_mem hm := hm.first_mem e
  second_mem hm := hm.second_mem e
  valid hm D := (hm.running_post e D).toValid
  itinerary hm := hm.itinerary e
  v_mem hm D := hm.post_mem e D
  fromMinus hm := hm.post_minus e
  R_limit hm D := (hm.post_minus e D).R (hm.running_post e D).toValid
  arm hm D := (hm.post_minus e D).arm e (hm.running_post e D) (hm.post_side e D)
  analytic_first hm := hm.analytic_first e
  analytic_second hm := hm.analytic_second e
  sum_pos hm := hm.sum_pos e mass

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
