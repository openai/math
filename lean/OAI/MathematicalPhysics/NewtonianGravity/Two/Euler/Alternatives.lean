module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Advance
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.DelaySpec

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Set Filter Real
open scoped Topology

variable {m : Wedge} {D : Wall} {z : State} {s t u v : ℝ}

/-! ## Growth, exceptionality via both post states -/

lemma Valid.growth_of_hyper (hz : m.Valid z) (hq : z.q = 0) (hh : m.Hyper D z) :
    Tendsto (fun t => (m.flow z t).v) atTop atTop := by
  rcases hz.radial_cases hq with h | ⟨L, he, _⟩
  · exact h
  · exact absurd hh (ToEuler.not_hyper he hz D)

lemma ToEuler.bddAbove {L : ℝ} (he : m.ToEuler z L) (hz : m.Running z) :
    BddAbove (range (fun t => (m.flow z t).v)) :=
  ⟨L, by rintro _ ⟨t, rfl⟩; exact (he.v_lt hz t).le⟩

lemma Exceptional.not_hyper (h : m.Exceptional) (hz : m.Valid z) (hq : z.q = 0)
    (he : m.FromMinus z) (D : Wall) : ¬ m.Hyper D z := by
  intro hh
  obtain ⟨B, hB⟩ := h z hz hq he
  obtain ⟨t, ht⟩ := ((hz.growth_of_hyper hq hh).eventually (eventually_gt_atTop B)).exists
  exact absurd (hB ⟨t, rfl⟩) ht.not_ge

/-- Sum of second velocities (normalized). -/
@[expose] noncomputable def secondSum (m : Wedge) := m.second .A + m.second .B

lemma secondSum_eq (m : Wedge) (D : Wall) :
    m.secondSum = m.second D + m.second D.other := by
  cases D
  · rfl
  · exact add_comm _ _

lemma rev_post (hs : m.secondSum = 0) (D : Wall) :
    (m.post D).rev = m.post D.other := by
  rw [post, post, rev_cross]
  congr 1
  est [hs, m.secondSum_eq D]

variable (e : EjectionSpec)
include e

lemma Pos.post_toEuler (hm : m.Pos) (hs : m.secondSum = 0) (D : Wall) :
    m.ToEuler (m.post D) 1 := by
  rw [← State.rev_rev (m.post D), rev_post hs]
  exact (hm.post_minus e _).rev (hm.running_post e _).toValid

lemma Pos.exceptional_of_zero (hm : m.Pos) (hs : m.secondSum = 0) :
    m.Exceptional := by
  intro z hz hq he
  by_cases hb : z = m.euler z.v
  · exact ⟨z.v, by
      rintro _ ⟨t, rfl⟩
      dsimp only
      rw [hb, hm.flow_euler (hz.euler_sq hb)]
    ⟩
  have hr : m.Running z := ⟨hz, hq, hb⟩
  obtain ⟨D, t, rfl⟩ := he.branch e hr
  exact ((hm.post_toEuler e hs D).flow (hm.running_post e D).toValid t).bddAbove hr

lemma Pos.not_exceptional (hm : m.Pos) {F : Wall} (h : m.Hyper F (m.post D)) :
    ¬ m.Exceptional := by
  have hz := hm.running_post e D
  exact fun he => he.not_hyper hz.toValid hz.zero (hm.post_minus e D) F h

/-! ## Velocity threshold for passages

Combine the following lemma with `chain_bound` and the first two
returns to get the assertions of Lemma `V:passage`. -/

lemma Valid.cross_threshold (hz : m.Valid z) (hs : m.flow z s = m.cross D u)
    (hu : u ∈ Ioo (-1) 1) :
    ∃ t > s, m.flow z t = m.launch D 0 (m.inp D u) ∧
      (∀ x ∈ Ioo s t, m.Inbound D (m.flow z x)) ∧
      (-m.first D < u → m.Exits D (m.flow z t)) ∧
      (u = -m.first D → m.Climbs D (m.flow z t)) ∧
      (u < -m.first D →
        m.Passage D u (m.pass D u) ∧
        m.pass D u ∈ Ioo (-1) 1 ∧
        ∃ r > t, m.flow z r = m.cross D.other (m.pass D u) ∧
          ∀ x ∈ Ioo t r, m.Inbound D (m.flow z x).rev) := by
  have hm := hz.pos
  have hi := hm.leg_finite D hu
  obtain ⟨t, ht, hl, hb⟩ := (hi.reaches hm hu.1).after hz hs
  refine ⟨t, ht, hl, hb, fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
  · rw [hl]
    exact hm.exits e ((hm.leg_threshold e D).lt_right hm hi hv)
  · rw [hl, hv, (hm.leg_threshold e D).inp e hm]
    exact hm.climbs_tip e D
  · have hp := hm.passage e ⟨hu.1.le, hv.le⟩
    have hv' := (hp.complete_iff e hm).mpr hv
    exact ⟨hp, ⟨hp.right_mem.1, hv'⟩, (hp.legs e hm).2.out_after hz hv' hl⟩

lemma Pos.hyper_cross (hm : m.Pos) (hu : u ∈ Ioo (-1) 1)
    (hv : -m.first D < u) : m.Hyper D (m.cross D u) := by
  have hz := hm.running_cross D hu
  obtain ⟨t, _, _, _, he, _⟩ := hz.cross_threshold e (m.flow_zero _) hu
  exact (hz.hyper_flow D t).mp (he hv).hyper

lemma Pos.hyper_of_return (hm : m.Pos) (hu : u ∈ Ioo (-1) 1)
    (hv : u < -m.first D) {F : Wall} (hh : m.Hyper F (m.cross D.other (m.pass D u))) :
    m.Hyper F (m.cross D u) := by
  have hz := hm.running_cross D hu
  obtain ⟨_, _, _, _, _, _, h⟩ := hz.cross_threshold e (m.flow_zero _) hu
  obtain ⟨_, _, r, _, hr, _⟩ := h hv
  exact (hz.hyper_flow F r).mp (by rwa [hr])

/-! ## Two-passage comparisons -/

lemma Pos.two_threshold (hm : m.Pos) (D : Wall) :
    m.Passage D (-m.second D.other) (-m.first D.other) := by
  simpa only [Wall.other_other] using (hm.passage_second e D.other).rev

lemma Passage.below_two (hp : m.Passage D u v) (hm : m.Pos) :
    v < -m.first D.other ↔ u < -m.second D.other :=
  hp.lt_iff e hm (hm.two_threshold e D)

lemma Passage.above_two (hp : m.Passage D u v) (hm : m.Pos) :
    -m.first D.other < v ↔ -m.second D.other < u :=
  (hm.two_threshold e D).lt_iff e hm hp

lemma Pos.complete (hm : m.Pos) (hu : u ∈ Ico (-1) (-m.first D)) :
    m.Passage D u (m.pass D u) ∧ m.pass D u ∈ Ioo (-1) 1 := by
  have hp := hm.passage e (Ico_subset_Icc_self hu)
  exact ⟨hp, hp.right_mem.1, (hp.complete_iff e hm).mpr hu.2⟩

/-! ## Positive second sum and the mass test -/

lemma Pos.third_exit (hm : m.Pos) (h : 0 < m.first D + m.second D) :
    m.Hyper D (m.post D) :=
  hm.hyper_cross e (hm.second_mem e D) (by est [h])

lemma Pos.fourth_exit (hm : m.Pos) (h : m.first D + m.second D < 0)
    (hs : 0 < m.secondSum) :
    m.Hyper D.other (m.post D) := by
  have hu := hm.second_mem e D
  have hv : m.second D < -m.first D := by est [h]
  obtain ⟨hp, hw⟩ := hm.complete e ⟨hu.1.le, hv⟩
  exact hm.hyper_of_return e hu hv (hm.hyper_cross e hw
    ((hp.above_two e hm).mpr (by est [hs, m.secondSum_eq D])))

lemma ExitTest.exit (h : m.ExitTest D) (hm : m.Pos) :
    ∃ F, m.Hyper D (m.post F) := by
  rcases h with h | ⟨h, hs⟩
  · exact ⟨D, hm.third_exit e h⟩
  · have hh := hm.fourth_exit e h (by rwa [m.secondSum_eq D])
    rw [Wall.other_other] at hh
    exact ⟨_, hh⟩

/-! ## Negative second sum -/

lemma Pos.second_lt (hm : m.Pos) (hs : m.secondSum ≤ 0) (D : Wall) :
    m.second D < -m.first D := by
  est [hs, m.secondSum_eq D, hm.cross_sum e D]

lemma Pos.four_complete (hm : m.Pos) (hs : m.secondSum < 0) (D : Wall) :
    let v := m.second D
    let w := m.pass D v
    let u := m.pass D.other w
    v < -m.first D ∧ w < -m.first D.other ∧
      m.Passage D v w ∧ m.Passage D.other w u ∧
      w ∈ Ioo (-1) 1 ∧ u ∈ Ioo (-1) 1 := by
  intro v w u
  have hv := hm.second_lt e hs.le D
  obtain ⟨p3, hw⟩ := hm.complete e ⟨(hm.second_mem e D).1.le, hv⟩
  have hw' := (p3.below_two e hm).mpr (by est [hs, m.secondSum_eq D])
  obtain ⟨p4, hu⟩ := hm.complete e ⟨hw.1.le, hw'⟩
  exact ⟨hv, hw', p3, p4, hw, hu⟩

lemma Pos.fifth_exit (hm : m.Pos) (hs : m.secondSum < 0)
    (ha : π < 5 * m.theta D + 2 * m.theta D.other) :
    m.Hyper D (m.post D) := by
  obtain ⟨hv, hw', p3, p4, hw, hu⟩ := hm.four_complete e hs D
  refine hm.hyper_of_return e (hm.second_mem e D) hv (hm.hyper_of_return e hw hw' ?_)
  rw [Wall.other_other]
  apply hm.hyper_cross e hu
  by_contra! hb
  have h5 := hm.before_threshold e ⟨hu.1.le, hb⟩
  est [ha, (hm.first_bounds e D).1, (hm.passage_second e D).advance_gt hm,
    p3.advance_gt hm, p4.advance_gt hm, h5]

/-! ## Ordered masses: conclusion using the finite tests -/

variable (mass : Checks.Mass.Spec) (delay : DelaySpec)
include mass delay

lemma Ordered.alternatives (hm : m.Ordered) :
    m.ExitTest .A ∨
      (π < 5 * m.theta .A + 2 * m.theta .B ∧
        ¬ (m.first .A + m.second .A = 0 ∧ m.first .B + m.second .B = 0)) := by
  by_cases h : 5 * m 0 ≤ m 1 ∨ m 2 ≤ 5 * m 0 ∨ π < 4 * m.theta .A + m.theta .B
  · exact .inl (hm.exitTest e mass h)
  · push Not at h
    exact .inr (delay.alternatives hm h.1 h.2.1 h.2.2)

lemma Ordered.alternative_angle (hm : m.Ordered) (hs : m.secondSum ≤ 0) :
    π < 5 * m.theta .A + 2 * m.theta .B := by
  rcases hm.alternatives e mass delay with hx | h
  · exact absurd hs (hx.sum_pos e hm.pos).not_ge
  · exact h.1

lemma Ordered.exit_test (hm : m.Ordered) (hs : 0 < m.secondSum) :
    ∃ D, m.ExitTest D := by
  rcases hm.alternatives e mass delay with hx | ⟨_, h⟩
  · exact ⟨_, hx⟩
  obtain ⟨D, hd⟩ : ∃ D, m.first D + m.second D ≠ 0 := by
    by_contra! hn
    exact h ⟨hn _, hn _⟩
  rcases lt_or_gt_of_ne hd with hn | hp
  · exact ⟨D.other, .inr ⟨by rwa [Wall.other_other], by rwa [← m.secondSum_eq]⟩⟩
  · exact ⟨D, .inl hp⟩

/-- Characterization by velocity sum. In this case the itinerary
`Pos.itinerary`, together with `rev_post`, describes exactly the two
branches as mutually reversed heteroclinics with contact words ABAB
and BABA. -/
theorem Ordered.exceptional_iff (hm : m.Ordered) :
    m.Exceptional ↔ m.secondSum = 0 := by
  refine ⟨fun he => ?_, hm.pos.exceptional_of_zero e⟩
  rcases lt_trichotomy m.secondSum 0 with hn | hz | hp
  · have h := hm.pos.fifth_exit e (D := .A) hn (hm.alternative_angle e mass delay hn.le)
    exact absurd he (hm.pos.not_exceptional e h)
  · exact hz
  · obtain ⟨_, hx⟩ := hm.exit_test e mass delay hp
    obtain ⟨_, h⟩ := hx.exit e hm.pos
    exact absurd he (hm.pos.not_exceptional e h)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

open Set Filter Real Delay Auxiliary
open scoped Topology

variable {m : Wedge} {z : State} {D : Wall} {d d' s t ρ : ℝ}

/-! ## Euler fall time -/

/-- Physical Euler collapse (equally ejection) time for square root
mass radius `ρ`. -/
@[expose] noncomputable def fallTime (m : Wedge) (ρ : ℝ) :=
  2 / (3 * m.bStar) * ρ^3

lemma Pos.collapse (hm : m.Pos) :
    let z := m.euler (-1)
    Tendsto (m.R z) atTop (𝓝 0) ∧ ∀ ρ, Tendsto (m.clock ρ z) atTop (𝓝 (m.fallTime ρ)) := by
  intro z
  have hz : m.Valid z := hm.valid_minus
  have hflow (t) : m.flow z t = z := hm.flow_euler (by est) t
  have he : m.FromMinus z :=
    tendsto_const_nhds.congr fun t => (hflow t).symm
  have hr : Tendsto (m.R z) atTop (𝓝 0) := by
    apply ((he.R hz).comp tendsto_neg_atTop_atBot).inv_tendsto_atTop.congr
    intro t
    have h := hz.R_add (-t) t
    rw [neg_add_cancel, R_zero, hflow] at h
    exact inv_eq_of_mul_eq_one_right h.symm
  let f := fun t => m.T z t + m.fallTime (m.R z t)
  have hf (t) : HasDerivAt f 0 t := by
    refine ((hz.hasDerivAt_T t).add (((hz.hasDerivAt_R t).pow 3).const_mul
      (2 / (3 * m.bStar)))).congr_deriv ?_
    rw [hflow, v_euler]
    norm_num
    est
  have hT : Tendsto (m.T z) atTop (𝓝 (f 0)) := by
    have h := (tendsto_const_nhds (x := f 0)).sub
      ((hr.pow 3).const_mul (2 / (3 * m.bStar)))
    rw [zero_pow (by decide), mul_zero, sub_zero] at h
    exact h.congr fun t => sub_eq_iff_eq_add.mpr
      (const_on ordConnected_univ (fun t _ => hf t) (mem_univ 0) (mem_univ t))
  refine ⟨hr, fun ρ => ?_⟩
  have h0 : m.fallTime ρ = ρ^3 * f 0 := by
    simp only [f, fallTime, T_zero, zero_add, R_zero, one_pow, mul_one]
    exact mul_comm _ _
  rw [h0]
  exact hT.const_mul _

/-! ## Two crossings of large radius -/

lemma Running.R_forward (hz : m.Running z) (hs : 0 ≤ s) (hr : 1 < m.R z s) (hst : s < t) :
    m.R z s < m.R z t := by
  have hv : 0 < (m.flow z s).v := by
    by_contra! h
    have ha : MonotoneOn (-(m.R z)) (Icc 0 s) := by
      refine mono_deriv ordConnected_Icc (fun x hx => ⟨_, (hz.hasDerivAt_R x).neg, ?_⟩)
      have hvx : (m.flow z x).v ≤ 0 := (hz.strict.monotone hx.2).trans h
      est [hvx, (hz.flow x).rate_nonneg, m.R_pos z x]
    apply hr.not_ge
    rw [← m.R_zero z]
    exact neg_le_neg_iff.mp (ha ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs)
  refine hz.strict_deriv ordConnected_Ici (f := m.R z) ?_ self_mem_Ici hst.le hst
  intro x hx
  have hvx : 0 < (m.flow z x).v := hv.trans_le (hz.strict.monotone hx)
  refine ⟨_, hz.hasDerivAt_R x, ?_, fun hi => ?_⟩
  · est [hvx, (hz.flow x).rate_nonneg, m.R_pos z x]
  · est [hvx, (hz.flow x).rate_pos hi, m.R_pos z x]

lemma Running.radius_time (hz : m.Running z) (hr : Tendsto (m.R z) atTop atTop) :
    ∃ b : ℝ → ℝ, Tendsto b atTop atTop ∧
      ∀ x > 1, 0 < b x ∧ ∀ t ≥ 0, m.R z t = x ↔ t = b x := by
  have hex (x : ℝ) (hx : 1 < x) : ∃ s, 0 < s ∧ m.R z s = x := by
    obtain ⟨t, ht, hb⟩ := ((eventually_ge_atTop 0).and
      (hr.eventually (eventually_gt_atTop x))).exists
    obtain ⟨s, hs, he⟩ := intermediate_value_Ioo ht hz.continuous_R.continuousOn
      ⟨(m.R_zero z).trans_lt hx, hb⟩
    exact ⟨s, hs.1, he⟩
  choose! b hb he using hex
  refine ⟨b, tendsto_atTop.mpr (fun t => ?_), fun x hx => ⟨hb x hx, fun t ht => ?_⟩⟩
  · filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (m.R z t)] with x hx hx'
    by_contra! hl
    exact (hz.R_forward (hb x hx).le (by rwa [he x hx]) hl).not_ge
      (by rwa [he x hx])
  · refine ⟨fun ht' => ?_, fun h => h.symm ▸ he x hx⟩
    rcases lt_trichotomy t (b x) with h | h | h
    · exact absurd (ht'.trans (he x hx).symm)
        (hz.R_forward ht (by rwa [ht']) h).ne
    · exact h
    · exact absurd ((he x hx).trans ht'.symm)
        (hz.R_forward (hb x hx).le (by rwa [he x hx]) h).ne

lemma Running.two_times (hz : m.Running z) (he : m.FromMinus z) (ht : m.ToEuler z 1)
    (hρ : 0 < ρ) :
    ∃ lo hi : ℝ → ℝ, Tendsto lo atTop atBot ∧ Tendsto hi atTop atTop ∧
      ∀ x > ρ, lo x < 0 ∧ 0 < hi x ∧
        ∀ t, ρ * m.R z t = x ↔ t = lo x ∨ t = hi x := by
  obtain ⟨L, hl, hL⟩ := hz.rev.radius_time ((he.rev hz.toValid).R hz.rev.toValid)
  obtain ⟨U, hu, hU⟩ := hz.radius_time (ht.R hz.toValid)
  have hr := tendsto_id.atTop_div_const hρ
  refine ⟨fun x => -L (x/ρ), fun x => U (x/ρ),
    tendsto_neg_atTop_atBot.comp (hl.comp hr), hu.comp hr, fun x hx => ?_⟩
  have h : 1 < x/ρ := by est [hx, hρ]
  obtain ⟨hl, hL⟩ := hL _ h
  obtain ⟨hu, hU⟩ := hU _ h
  refine ⟨neg_neg_of_pos hl, hu, fun t => ?_⟩
  rw [mul_comm, ← eq_div_iff hρ.ne']
  constructor
  · intro he
    rcases le_total 0 t with ht | ht
    · exact .inr ((hU t ht).mp he)
    · exact .inl (neg_eq_iff_eq_neg.mp ((hL (-t) (neg_nonneg.mpr ht)).mp
        (by rwa [hz.R_rev, neg_neg])))
  · rintro (rfl | rfl)
    · rw [← hz.R_rev]
      exact (hL _ hl.le).mpr rfl
    · exact (hU _ hu.le).mpr rfl

@[expose] def EqualRadiusDelay (m : Wedge) (D : Wall) (r Δ : ℝ) : Prop :=
  let z := m.post D
  let ρ := r * √(rad m)
  ∃ lo hi : ℝ → ℝ,
    (∀ x > r, lo x < 0 ∧ 0 < hi x ∧
      ∀ t, r * m.R z t = x ↔ t = lo x ∨ t = hi x) ∧
    Tendsto (fun x => clk m *
      ((m.clock ρ z (hi x) - m.clock ρ z (lo x)) -
        2 * m.fallTime (x * √(rad m)))) atTop (𝓝 Δ)

lemma Pos.delay_units_pos (hm : m.Pos) : 0 < rad m ∧ 0 < clk m := by
  have hM : 0 < Delay.M m := add_pos (hm 0) (hm 1)
  have hc : 0 < Delay.c m := div_pos (hm 2) hM
  rw [rad, clk]
  constructor <;> est [hM, hc]

variable (e : EjectionSpec)
include e

lemma Pos.equalRadiusDelay (hm : m.Pos) (hs : m.secondSum = 0) (hd : TwoEnds m D d)
    {r : ℝ} (hr : 0 < r) :
    m.EqualRadiusDelay D r (r^3 * (scale m * d)) := by
  let z := m.post D
  let ρ := r * √(rad m)
  have hz : m.Running z := hm.running_post e D
  obtain ⟨l, u, hl, hu, hb⟩ :=
    hz.two_times (hm.post_minus e D) (hm.post_toEuler e hs D) hr
  have h := ((Tendsto.comp hd (hl.prodMk hu)).const_mul (ρ^3)).const_mul (clk m)
  refine ⟨l, u, hb, ?_⟩
  have hscale : clk m * (ρ^3 * d) = r^3 * (scale m * d) := by
    rw [scale]
    dsimp only [ρ]
    rw [mul_pow, show √(rad m)^3 = rad m * √(rad m) by
      rw [pow_succ, Real.sq_sqrt hm.delay_units_pos.1.le]]
    est
  rw [hscale] at h
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop r] with x hx
  dsimp only [Function.comp_apply, clock, fallTime]
  have hpow (t : ℝ) (ht : t = l x ∨ t = u x) :
      ρ^3 * m.R (m.post D) t ^ 3 = (x * √(rad m)) ^ 3 := by
    have ht' : ρ * m.R (m.post D) t = x * √(rad m) := by
      rw [← ((hb x hx).2.2 t).mpr ht]
      exact mul_right_comm _ _ _
    rw [← mul_pow, ht']
  rw [mul_sub, mul_left_comm (ρ^3) (2 / _), mul_add (ρ^3),
    hpow _ (.inl rfl), hpow _ (.inr rfl), mul_sub (ρ^3)]
  rw [← two_mul, mul_left_comm (2 / _) 2]

omit e

/-! ## Delay at general sections and transfer to gates -/

private lemma InDelay.unique (h : m.InDelay z d) (h' : m.InDelay z d') :
    d = d' := tendsto_nhds_unique h h'

private lemma InDelay.shift (h : m.InDelay z d) (hz : m.Valid z) (s : ℝ) :
    m.InDelay (m.flow z s) ((d + m.T z s) / m.R z s ^ 3) := by
  unfold InDelay at *
  have h := ((h.comp (tendsto_atBot_add_const_left _ s tendsto_id)).add_const
    (m.T z s)).div_const (m.R z s ^ 3)
  refine h.congr fun t => ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [hz.T_add, hz.R_add, mul_pow, div_eq_iff (pow_pos (m.R_pos z s) 3).ne']
  est

private lemma Valid.shift_rate (hz : m.Valid z) (s : ℝ) (f : State → ℝ)
    (h : Tendsto (fun t => m.R z t ^ 3 * f (m.flow z t)) atBot (𝓝 0)) :
    Tendsto (fun t => m.R (m.flow z s) t ^ 3 * f (m.flow (m.flow z s) t))
      atBot (𝓝 0) := by
  have h := (h.comp (tendsto_atBot_add_const_left _ s tendsto_id)).div_const (m.R z s ^ 3)
  rw [zero_div] at h
  refine h.congr fun t => ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [hz.R_add, hz.flow_add, mul_pow, div_eq_iff (pow_pos (m.R_pos z s) 3).ne']
  est

include e

lemma FromMinus.delay_data (he : m.FromMinus z) (hz : m.Running z) (delay : DelaySpec) :
    (∃ d, m.InDelay z d) ∧
      Tendsto (fun t => m.R z t ^ 3 * ((m.flow z t).v + 1)) atBot (𝓝 0) ∧
      Tendsto (fun t => m.R z t ^ 3 * m.w (m.flow z t)) atBot (𝓝 0) := by
  have hm := hz.pos
  obtain ⟨D, s, rfl⟩ := he.branch e hz
  have hp := (hm.running_post e D).toValid
  obtain ⟨_, hd⟩ := delay.exists_inDelay hm D
  exact ⟨⟨_, hd.shift hp s⟩, hp.shift_rate s (fun y => y.v + 1) (delay.v_rate hm D),
    hp.shift_rate s _ (delay.w_rate hm D)⟩

lemma Ordered.delay_positive (hm : m.Ordered) (hs : m.secondSum = 0)
    (delay : DelaySpec) (hz : m.Running z) (he : m.FromMinus z)
    (hd : m.InDelay z d) (hd' : m.InDelay z.rev d') :
    0 < d + d' := by
  obtain ⟨D, s, rfl⟩ := he.branch e hz
  have hp := (hm.pos.running_post e D).toValid
  obtain ⟨a, ha⟩ := delay.exists_inDelay hm.pos D
  obtain ⟨b, hb⟩ := delay.exists_inDelay hm.pos D.other
  have hab : 0 < a + b := by
    cases D
    · exact delay.positive hm hs ha hb
    · rw [add_comm]
      exact delay.positive hm hs hb ha
  rw [← rev_post hs] at hb
  have hb' := hb.shift hp.rev (-s)
  rw [hp.flow_rev, hp.T_rev, hp.R_rev, neg_neg] at hb'
  rw [hd.unique (ha.shift hp s), hd'.unique hb', ← add_div]
  exact div_pos (by est [hab]) (pow_pos (m.R_pos _ _) _)

lemma ToEuler.approach (he : m.ToEuler z 1) (hz : m.Running z)
    (delay : DelaySpec) (hv : -1 < z.v)
    (hs : ∀ᶠ t in atTop, z.v * D.sgn * m.w (m.flow z t) < 0) :
    ∃ d, m.Approach D z d := by
  obtain ⟨⟨d, hd⟩, hv', hw⟩ := (he.rev hz.toValid).delay_data e hz.rev delay
  refine ⟨d, he, he.R hz.toValid, ?_, ?_, ?_, ?_, hs⟩
  · unfold InDelay at hd
    refine (hd.comp tendsto_neg_atTop_atBot).congr fun t => ?_
    dsimp only [Function.comp_apply]
    rw [hz.T_rev, hz.R_rev, neg_neg, neg_neg]
  · intro t ht
    refine ⟨lt_of_lt_of_le ?_ (hz.strict.monotone ht), he.v_lt hz t⟩
    rwa [flow_zero]
  · have h := (hv'.comp tendsto_neg_atTop_atBot).neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    dsimp only [Function.comp_apply]
    rw [hz.R_rev, hz.flow_rev, neg_neg, State.v_rev]
    est
  · have h := (hw.comp tendsto_neg_atTop_atBot).neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    dsimp only [Function.comp_apply]
    rw [hz.R_rev, hz.flow_rev, neg_neg, w_rev, mul_neg, neg_neg]

omit e

private lemma Approach.inDelay (h : m.Approach D z d) (hz : m.Valid z) :
    m.InDelay z.rev d := by
  unfold InDelay
  refine (h.delay.comp tendsto_neg_atBot_atTop).congr fun t => ?_
  rw [hz.T_rev, hz.R_rev, neg_neg]
  rfl

include e

lemma Ordered.approach_sum (hm : m.Ordered) (hs : m.secondSum = 0)
    (delay : DelaySpec) (hz : m.Running z)
    (h : m.Approach D z d) (h' : m.Approach D z.rev d') :
    0 < d + d' :=
  hm.delay_positive e hs delay hz.rev (ToEuler.rev h.limit hz.toValid)
    (h.inDelay hz.toValid) (h'.inDelay hz.rev.toValid)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Set Filter Real
open scoped Topology

namespace Wedge
variable {m : Wedge} {D : Wall} {z : State} {t p q r : ℝ}

lemma Valid.hyper_angle (hz : m.Valid z) (hh : m.Hyper D z) :
    Tendsto (fun t => m.angle D (m.flow z t)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (tailSpec.binary hz hh.escape hh.sq zero_lt_one).bounded
  have hr : Tendsto (fun t => m.R z t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp (hz.escape_R hh.escape)
  have hs : Tendsto (fun t => m.Y D 1 z t / m.R z t ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop hr)
      (.of_forall fun t => div_nonneg ((hz.flow t).y_nonneg _ D) (sq_nonneg _))
      (hC.mono fun t h => div_le_div_of_nonneg_right h (sq_nonneg _))
  have h := (continuous_arcsin.tendsto 0).comp hs
  rw [arcsin_zero] at h
  refine h.congr fun t => ?_
  rw [Function.comp_apply, Y, y, one_mul,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (m.R_pos z t).ne')]
  obtain ⟨hl, hu⟩ := (hz.flow t).ang_mem D
  exact arcsin_sin (by est [hl, pi_pos]) (hu.trans hz.pos.alpha_lt.le)

lemma Itinerary.interior (h : m.Itinerary D p q r) (hm : m.Pos)
    (ht : t ≤ 0) (hp : t ≠ p) (hr : t ≠ r) :
    m.Interior (m.flow (m.post D) t) := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [flow_zero]
    exact hm.interior_cross ..
  rcases lt_or_gt_of_ne hp with h₁|h₁
  · exact (h.in_a t h₁).interior
  rcases lt_trichotomy t q with h₂|rfl|h₂
  · exact (h.out_a t ⟨h₁, h₂⟩).interior
  · rw [h.cross_b]
    exact hm.interior_cross ..
  rcases lt_or_gt_of_ne hr with h₃|h₃
  · exact (h.in_c t ⟨h₂, h₃⟩).interior
  · exact (h.out_c t ⟨h₃, ht⟩).interior

lemma Itinerary.contacts (h : m.Itinerary D p q r) (hm : m.Pos) (ht : t ≤ 0) :
    (m.Contact D (m.flow (m.post D) t) ↔ t = p) ∧
      (m.Contact D.other (m.flow (m.post D) t) ↔ t = r) := by
  have ne := (h.ab.trans h.bc).ne
  by_cases hp : t = p
  · subst t
    exact ⟨iff_of_true h.contact_a rfl, iff_of_false (h.contact_a.not_other hm) ne⟩
  by_cases hr : t = r
  · subst t
    exact ⟨iff_of_false (fun hd => hd.not_other hm h.contact_c) hp, iff_of_true h.contact_c rfl⟩
  have hi := h.interior hm ht hp hr
  exact ⟨iff_of_false (hi.not_contact D) hp, iff_of_false (hi.not_contact _) hr⟩

end Wedge

namespace Passages
open Delay

structure ResSpec : Prop where
  branches {m : Wedge} (hm : m.Pos) :
    BijOn (fun p : Wall × ℝ => m.flow (m.post p.1) p.2)
      univ {z | m.Running z ∧ m.FromMinus z}
  velocities {m : Wedge} (hm : m.Pos) (D : Wall) :
    m.first D ∈ Ioo (-1) 1 ∧ m.second D ∈ Ioo (-1) 1
  itinerary {m : Wedge} (hm : m.Pos) (D : Wall) :
    ∃ p q r, m.Itinerary D p q r ∧ ∀ t ≤ 0,
      (m.Contact D (m.flow (m.post D) t) ↔ t = p) ∧
      (m.Contact D.other (m.flow (m.post D) t) ↔ t = r)

  scalar {m : Wedge} (hm : m.Pos) (D : Wall) :
    m.ScalarRun D (-1) (m.first D) ∧ m.ScalarRun D.other (m.first D) (m.second D)
  coverage {m : Wedge} (hm : m.Pos) (hr : Checks.Mass.Region (m 0) (m 1) (m 2)) :
    0 < m.first .A + m.second .A ∨
      (m.first .B + m.second .B < 0 ∧ 0 < m.second .A + m.second .B)

  mass_exit {m : Wedge} (hm : m.Ordered) (h : 5 * m 0 ≤ m 1 ∨ m 2 ≤ 5 * m 0) :
    ∃ D, m.Hyper .A (m.post D) ∧
      Tendsto (fun t => (m.flow (m.post D) t).v) atTop atTop ∧
      Tendsto (fun t => (m.flow (m.post D) t).theta) atTop (𝓝 0)

  exceptional {m : Wedge} (hm : m.Ordered) :
    m.Exceptional ↔ m.second .A + m.second .B = 0
  heteroclinic {m : Wedge} (hm : m.Ordered) (he : m.Exceptional) (D : Wall) :
    Tendsto (m.flow (m.post D)) atTop (𝓝 (m.euler 1)) ∧
      ∀ t, m.flow (m.post D) t = (m.flow (m.post D.other) (-t)).rev
  delay {m : Wedge} (hm : m.Ordered) (he : m.Exceptional) :
    63/128 < Delay.a m ∧ delta m < 1/4 ∧
      ∀ r : ℝ, 0 < r → ∃ Δ ∈ Ioo (delta m / 4 * r^3) (delta m * r^3),
        ∀ D, m.EqualRadiusDelay D r Δ

theorem resultsSpec (mass : Checks.Mass.Spec) (e : EjectionSpec) (delay : DelaySpec) :
    ResSpec where
  branches hm := hm.bijective_branches e
  velocities hm D := ⟨hm.first_mem e D, hm.second_mem e D⟩
  itinerary hm D := by
    obtain ⟨p, q, r, h⟩ := hm.itinerary e D
    exact ⟨p, q, r, h, fun _ => h.contacts hm⟩
  scalar hm D := ⟨(hm.passage_first e D).scalar hm, (hm.passage_second e D).scalar hm⟩
  coverage hm hr := hm.test_region e mass hr
  mass_exit hm h := by
    obtain ⟨D, hh⟩ := (hm.exitTest e mass (h.imp id Or.inl)).exit e hm.pos
    have hz := hm.pos.running_post e D
    exact ⟨D, hh, hz.growth_of_hyper hz.zero hh, hz.hyper_angle hh⟩
  exceptional hm := hm.exceptional_iff e mass delay
  heteroclinic hm he D := by
    have hs := (hm.exceptional_iff e mass delay).mp he
    refine ⟨hm.pos.post_toEuler e hs D, fun t => ?_⟩
    rw [← Wedge.rev_post hs D, (hm.pos.running_post e D).flow_rev, neg_neg, State.rev_rev]
  delay hm he := by
    have hs := (hm.exceptional_iff e mass delay).mp he
    obtain ⟨_, hA⟩ := delay.exists_inDelay hm.pos .A
    obtain ⟨_, hB⟩ := delay.exists_inDelay hm.pos .B
    obtain ⟨ha, hδ, ⟨hl, hu⟩, hd⟩ := delay.bounds hm hs hA hB
    refine ⟨ha, hδ, fun r hr => ⟨_, ?_, fun D => hm.pos.equalRadiusDelay e hs (hd D).2 hr⟩⟩
    exact ⟨by est [hl, hr], by est [hu, hr]⟩

end Passages
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
