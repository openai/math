module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Inbound

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Set Filter Real Auxiliary
open scoped Topology

namespace Auxiliary

lemma continuous_strict_anti {S T : Set ℝ} (hT : T.OrdConnected)
    {f : ℝ → ℝ} (hf : StrictAntiOn f S) (hm : MapsTo f S T) (hs : SurjOn f S T) :
    ContinuousOn f S := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : a ∈ T
    · obtain ⟨y, hy, rfl⟩ := hs h
      have hxy := (hf.lt_iff_gt hy hx).mp ha
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds hxy)] with z hz hzy
      exact hf hz hy hzy
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact lt_of_not_ge fun h' => h (hT.out (hm hz) (hm hx) ⟨h', ha.le⟩)
  · intro a ha
    by_cases h : a ∈ T
    · obtain ⟨y, hy, rfl⟩ := hs h
      have hyx := (hf.lt_iff_gt hx hy).mp ha
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds hyx)] with z hz hyz
      exact hf hy hz hyz
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact lt_of_not_ge fun h' => h (hT.out (hm hx) (hm hz) ⟨ha.le, h'⟩)

private lemma extend_closed {a b u v : ℝ} (hab : a < b) (huv : u < v)
    {f : ℝ → ℝ} (hf : StrictAntiOn f (Ioo a b))
    (hm : MapsTo f (Ioo a b) (Ioo u v)) (hs : SurjOn f (Ioo a b) (Ioo u v)) :
    ∃ g, EqOn g f (Ioo a b) ∧ g a = v ∧ g b = u ∧ ContinuousOn g (Icc a b) := by
  let g x := if x = a then v else if x = b then u else f x
  have he : EqOn g f (Ioo a b) := fun x hx => by simp [g, hx.1.ne', hx.2.ne]
  have ha : g a = v := by simp [g]
  have hb : g b = u := by simp [g, hab.ne']
  refine ⟨g, he, ha, hb, continuous_strict_anti (ordConnected_Icc (a := u) (b := v)) ?_ ?_ ?_⟩
  · intro x hx y hy hxy
    have hay := hx.1.trans_lt hxy
    have hxb := hxy.trans_le hy.2
    rcases hx.1.eq_or_lt with rfl | h <;>
      rcases hy.2.eq_or_lt with rfl | h'
    · rwa [ha, hb]
    · rw [ha, he ⟨hay, h'⟩]
      exact (hm ⟨hay, h'⟩).2
    · rw [hb, he ⟨h, hxb⟩]
      exact (hm ⟨h, hxb⟩).1
    · rw [he ⟨h, hxb⟩, he ⟨hay, h'⟩]
      exact hf ⟨h, hxb⟩ ⟨hay, h'⟩ hxy
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | h
    · rw [ha]; exact ⟨huv.le, le_rfl⟩
    rcases hx.2.eq_or_lt with rfl | h'
    · rw [hb]; exact ⟨le_rfl, huv.le⟩
    rw [he ⟨h, h'⟩]
    exact Ioo_subset_Icc_self (hm ⟨h, h'⟩)
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | h
    · exact ⟨b, ⟨hab.le, le_rfl⟩, hb⟩
    rcases hx.2.eq_or_lt with rfl | h'
    · exact ⟨a, ⟨le_rfl, hab.le⟩, ha⟩
    obtain ⟨y, hy, rfl⟩ := hs ⟨h, h'⟩
    exact ⟨y, Ioo_subset_Icc_self hy, he hy⟩

end Auxiliary

variable {m : Wedge} {D : Wall} {z : State} {s t u v x : ℝ}

lemma Valid.cont_v (hz : m.Valid z) : Continuous (fun t => (m.flow z t).v) :=
  State.continuous_v.comp hz.continuous_flow

lemma FromMinus.v_lt (he : m.FromMinus z) (hz : m.Running z) (t : ℝ) :
    -1 < (m.flow z t).v :=
  (he.flow hz.toValid t).start_lt (hz.flow t)

private lemma Leg.interval (h : m.Leg D u v) (hm : m.Pos) :
    let z := m.launch D 0 v
    ∃ I : Set ℝ, I.OrdConnected ∧
      (∀ t ∈ I, m.Inbound D (m.flow z t) ∧
        (m.flow z t).v ∈ Ioo u v ∧ m.Reaches D (m.flow z t) v) ∧
      SurjOn (fun t => m.angle D (m.flow z t)) I (Ioo 0 (m.theta D)) ∧
      SurjOn (fun t => (m.flow z t).v) I (Ioo u v) := by
  intro z
  have hz : m.Running z := hm.running_launch D v
  let a := fun t => m.angle D (m.flow z t)
  let f := fun t => (m.flow z t).v
  have ha : Continuous a := hz.cont_angle D
  have hf : Continuous f := hz.cont_v
  have ha0 : a 0 = 0 := by dsimp [a]; rw [flow_zero]; exact m.angle_launch ..
  have hf0 : f 0 = v := by dsimp [f]; rw [flow_zero]; rfl
  have hv {t} (ht : t < 0) : f t < v := (hz.v_lt ht).trans_eq hf0
  rcases h with ⟨rfl, he, hi⟩ | ⟨_, s, hs, he, hi⟩
  · refine ⟨Iio 0, ordConnected_Iio, ?_, ?_, ?_⟩
    · exact fun t ht => ⟨hi t ht, ⟨he.v_lt hz t, hv ht⟩,
        hm.launch_reaches ht (fun x hx => hi x hx.2)⟩
    · intro x hx
      have hl : Tendsto a atBot (𝓝 (m.theta D)) := by
        rw [← m.angle_euler D (-1)]
        exact ((m.continuous_angle D).tendsto _).comp he
      obtain ⟨s, hs, hb⟩ := ((eventually_le_atBot 0).and (hl.eventually (lt_mem_nhds hx.2))).exists
      obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' hs ha.continuousOn
        ⟨ha0.trans_lt hx.1, hb⟩
      exact ⟨t, ht.2, he⟩
    · intro x hx
      have hl : Tendsto f atBot (𝓝 (-1)) := (State.continuous_v.tendsto _).comp he
      obtain ⟨s, hs, hb⟩ := ((eventually_le_atBot 0).and (hl.eventually (gt_mem_nhds hx.1))).exists
      obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hs hf.continuousOn
        ⟨hb, hx.2.trans_eq hf0.symm⟩
      exact ⟨t, ht.2, he⟩
  · change m.flow z s = _ at he
    have has : a s = m.theta D := by dsimp [a]; rw [he, angle_cross]
    have hfs : f s = u := by dsimp [f]; rw [he, v_cross]
    refine ⟨Ioo s 0, ordConnected_Ioo, ?_, ?_, ?_⟩
    · exact fun t ht => ⟨hi t ht, ⟨hfs.symm.trans_lt (hz.v_lt ht.1), hv ht.2⟩,
        hm.launch_reaches ht.2 (fun x hx => hi x ⟨ht.1.trans hx.1, hx.2⟩)⟩
    · exact fun x hx => intermediate_value_Ioo' hs.le ha.continuousOn
        ⟨ha0.trans_lt hx.1, hx.2.trans_eq has.symm⟩
    · exact fun x hx => intermediate_value_Ioo hs.le hf.continuousOn
        ⟨hfs.trans_lt hx.1, hx.2.trans_eq hf0.symm⟩

lemma Inbound.heading_w (hi : m.Inbound D z) (hm : m.Pos) : D.sgn * m.w z < 0 := by
  rw [w]
  est [hm.reg_pos hi.interior, hi.heading]

lemma Running.dv_dangle (hz : m.Running z) (hi : m.Inbound D z) :
    (m.field z).v * (z.slow * (D.sgn * z.n))⁻¹ =
      -√(m.V (m.ang D (m.angle D z)) / m.star - z.v ^ 2) / 2 := by
  have hi' := hi.interior
  rw [angle, ang_ang, ← hz.energy_zero hi', hz.field_v hi',
    add_sub_cancel_left, hz.zero, zero_div, add_zero, rate]
  have hw := hi.heading_w hz.pos
  have hs : √((m.w z)^2) = -(D.sgn * m.w z) := by
    est [hw, D.sgn_sq]
  rw [hs]
  rw [← div_eq_mul_inv, div_eq_iff (mul_neg_of_pos_of_neg z.slow_pos hi.heading).ne,
    ← hi'.reg_mul_w hz.pos]
  est [D.sgn_sq]

/-- Properties of the radial velocity as a function of angular distance. -/
structure Profile (m : Wedge) (D : Wall) (u v : ℝ) (f : ℝ → ℝ) : Prop where
  wall : f 0 = v
  euler : f (m.theta D) = u
  continuous : ContinuousOn f (Icc 0 (m.theta D))
  bounds : MapsTo f (Ioo 0 (m.theta D)) (Ioo u v)
  state {x : ℝ} (hx : x ∈ Ioo 0 (m.theta D)) :
    ∃ z, m.Running z ∧ m.Inbound D z ∧
      m.angle D z = x ∧ z.v = f x ∧ m.Reaches D z v
  deriv {x : ℝ} (hx : x ∈ Ioo 0 (m.theta D)) :
    HasDerivAt f (-√(m.V (m.ang D x) / m.star - f x ^ 2) / 2) x

lemma Leg.profile (h : m.Leg D u v) (hm : m.Pos) :
    ∃ f, m.Profile D u v f := by
  let J := Ioo 0 (m.theta D)
  let z := m.launch D 0 v
  let a := fun t => m.angle D (m.flow z t)
  have hz : m.Running z := hm.running_launch D v
  obtain ⟨I, hI, hi, hs, hv⟩ := h.interval hm
  have ha : StrictAntiOn a I :=
    fun _ hs _ ht hst => hz.inbound_angle_lt hst
      (fun x hx => (hi x (hI.out hs ht (Ioo_subset_Icc_self hx))).1)
  have hm' : MapsTo a I J := fun t ht => (hi t ht).1.angle_mem
  have : ∀ x ∈ J, ∃ t ∈ I, a t = x := fun _ hx => hs hx
  choose! b hb hab using this
  have hba : ∀ t ∈ I, b (a t) = t :=
    fun t ht => ha.injOn (hb _ (hm' ht)) ht (hab _ (hm' ht))
  have hb' : StrictAntiOn b J := by
    intro x hx y hy hxy
    exact (ha.lt_iff_gt (hb _ hx) (hb _ hy)).mp (by rwa [hab _ hx, hab _ hy])
  have hb'' := continuous_strict_anti hI hb' (fun _ => hb _)
    (fun t ht => ⟨a t, hm' ht, hba t ht⟩)
  let g := fun x => (m.flow z (b x)).v
  have hg : StrictAntiOn g J :=
    fun _ hx _ hy hxy => hz.v_lt (hb' hx hy hxy)
  have hg' : MapsTo g J (Ioo u v) := fun x hx => (hi _ (hb x hx)).2.1
  have hg'' : SurjOn g J (Ioo u v) := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hv hy
    refine ⟨a t, hm' ht, ?_⟩
    dsimp [g]
    rw [hba t ht]
  obtain ⟨f, he, hw, hr, hc⟩ :=
    extend_closed (hm.theta_pos D) (h.lt hm) hg hg' hg''
  refine ⟨f, hw, hr, hc, ?_, ?_, ?_⟩
  · intro x hx
    rw [he hx]
    exact hg' hx
  · intro x hx
    obtain ⟨hi, _, hr⟩ := hi _ (hb x hx)
    exact ⟨_, hz.flow _, hi, hab _ hx, (he hx).symm, hr⟩
  · intro x hx
    have hn : J ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hi := (hi _ (hb x hx)).1
    have hbder := HasDerivAt.of_local_left_inverse (hb''.continuousAt hn)
      (hz.deriv_angle D _)
      (mul_neg_of_pos_of_neg (State.slow_pos _) hi.heading).ne
      (eventually_of_mem hn hab)
    have hd := (hz.hasDerivAt_v _).comp _ hbder
    dsimp [a] at hab
    rw [(hz.flow _).dv_dangle hi, hab _ hx] at hd
    rw [he hx]
    exact hd.congr_of_eventuallyEq (eventually_of_mem hn he)

/-! ## Order -/

variable {u' v' : ℝ}

lemma Auxiliary.ivt_compare {f g : ℝ → ℝ} (hst : s ≤ t)
    (hf : ContinuousOn f (Icc s t)) (hg : ContinuousOn g (Icc s t))
    (hs : f s < g s) (ht : g t < f t) :
    ∃ x ∈ Ioo s t, f x = g x := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo hst (hf.sub hg)
    ⟨sub_neg.mpr hs, sub_pos.mpr ht⟩
  exact ⟨x, hx, sub_eq_zero.mp he⟩

lemma Profile.match_state {f : ℝ → ℝ} (hf : m.Profile D u v f)
    (hz : m.Running z) (hi : m.Inbound D z)
    (hr : m.Reaches D z v') (he : z.v = f (m.angle D z)) :
    v' = v := by
  obtain ⟨y, hy, hi', ha, hv, hr'⟩ := hf.state hi.angle_mem
  have hyz := hy.eq_of_angle hz hi'.heading hi.heading ha (hv.trans he.symm)
  rw [hyz] at hr'
  exact hr.unique hr'

lemma Leg.lt_right (h : m.Leg D u v) (hm : m.Pos) (h' : m.Leg D u' v')
    (hu : u < u') : v < v' := by
  obtain ⟨f, hf⟩ := h.profile hm
  obtain ⟨g, hg⟩ := h'.profile hm
  rcases lt_trichotomy v v' with h | rfl | hv
  · exact h
  · exact absurd (h.left_unique h') hu.ne
  obtain ⟨x, hx, he⟩ := ivt_compare (hm.theta_pos D).le hg.continuous hf.continuous
    (by rwa [hf.wall, hg.wall]) (by rwa [hf.euler, hg.euler])
  obtain ⟨z, hz, hi, rfl, hzv, hr⟩ := hg.state hx
  exact absurd (hf.match_state hz hi hr (hzv.trans he)) hv.ne

variable (e : EjectionSpec)
include e

lemma Pos.mono_inp (hm : m.Pos) (D : Wall) :
    StrictMonoOn (m.inp D) (Ico (-1) 1) :=
  fun _ hu _ hv => (hm.leg e D hu).lt_right hm (hm.leg e D hv)

lemma Leg.lt_iff (h : m.Leg D u v) (hm : m.Pos) (h' : m.Leg D u' v') :
    v < v' ↔ u < u' := by
  rw [← h.inp e hm, ← h'.inp e hm]
  exact (hm.mono_inp e D).lt_iff_lt h.mem h'.mem

lemma Leg.le_iff (h : m.Leg D u v) (hm : m.Pos) (h' : m.Leg D u' v') :
    v ≤ v' ↔ u ≤ u' := by
  rw [← not_lt, h'.lt_iff e hm h, not_lt]

lemma Leg.tip_le (h : m.Leg D u v) (hm : m.Pos) : m.tip D ≤ v :=
  ((hm.leg_tip e D).le_iff e hm h).mpr h.mem.1

omit e

/-! ## Backward from contact -/

/-- Before contact, if the angle stays on this side and the radial velocity
has magnitude at most 1, we must point strictly inwards. -/
lemma Running.forced (hz : m.Running z) (hst : s < t)
    (hd : m.Contact D (m.flow z t))
    (hs : ∀ x ∈ Icc s t, m.angle D (m.flow z x) ≤ m.theta D)
    (hv : -1 ≤ (m.flow z s).v) (hw : (m.flow z t).v ≤ 1) :
    m.Interior (m.flow z s) ∧ D.sgn * (m.flow z s).n < 0 := by
  let a := fun x => m.angle D (m.flow z x)
  have ha : Continuous a := hz.cont_angle D
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hst.le) ha.continuousOn
  have hp : 0 < a x := by
    obtain ⟨y, hy, hi⟩ := hz.exists_interior hst
    exact (hi.angle_pos D).trans_le (hmax (Ioo_subset_Icc_self hy))
  have hxt : x < t := hx.2.lt_of_ne (fun he => hp.ne
    (by rw [he]; exact Eq.symm hd))
  have hi := (m.interior_iff_angle D).mpr
    ⟨hp, (hs x hx).trans_lt (hz.pos.theta_lt D)⟩
  have hne := (hz.flow x).n_ne hi
    ⟨hv.trans (hz.strict.monotone hx.1), (hz.strict.monotone hx.2).trans hw⟩
  have hne' : D.sgn * (m.flow z x).n ≠ 0 :=
    mul_ne_zero (by est [D.sgn_sq]) hne
  have hd : HasDerivAt a _ x := hz.deriv_angle D x
  rcases lt_or_gt_of_ne hne' with h | h
  · rcases hx.1.eq_or_lt with rfl | hsx
    · exact ⟨hi, h⟩
    · exact absurd (boundary_deriv hsx hd (fun y hy =>
        hmax ⟨hy.1, hy.2.le.trans hx.2⟩))
        (mul_neg_of_pos_of_neg (State.slow_pos _) h).not_ge
  · have hr := right_gt hd (mul_pos (State.slow_pos _) h)
    obtain ⟨y, hy, hy'⟩ := (hr.and (show ∀ᶠ y in 𝓝[>] x, y ∈ Ioc x t from
      Ioc_mem_nhdsGT hxt)).exists
    exact absurd (hmax ⟨hx.1.trans hy'.1.le, hy'.2⟩) hy.not_ge

lemma Running.forced_inbound (hz : m.Running z) (hst : s < t)
    (hd : m.Contact D (m.flow z t))
    (hs : ∀ x ∈ Icc s t, m.angle D (m.flow z x) < m.theta D)
    (hv : -1 ≤ (m.flow z s).v) (hw : (m.flow z t).v ≤ 1) :
    m.Inbound D (m.flow z s) := by
  obtain ⟨hi, hn⟩ := hz.forced hst hd (fun x hx => (hs x hx).le) hv hw
  exact ⟨hi, hs s ⟨le_rfl, hst.le⟩, hn⟩

lemma Auxiliary.last_above {f : ℝ → ℝ} (hf : Continuous f) (hst : s ≤ t)
    (hs : v ≤ f s) (ht : f t < v) :
    ∃ x ∈ Ico s t, f x = v ∧ ∀ y ∈ Ioc x t, f y < v := by
  obtain ⟨x, ⟨hx, hxv⟩, hg⟩ :=
    (isCompact_Icc.inter_right (isClosed_le continuous_const hf)).exists_isGreatest
      ⟨s, ⟨le_rfl, hst⟩, hs⟩
  change v ≤ f x at hxv
  refine ⟨x, ⟨hx.1, hx.2.lt_of_ne (by rintro rfl; exact ht.not_ge hxv)⟩, ?_, ?_⟩
  · obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hx.2 hf.continuousOn ⟨ht.le, hxv⟩
    have hxy := hy.1.antisymm (hg ⟨⟨hx.1.trans hy.1, hy.2⟩, he.ge⟩)
    rwa [hxy]
  · exact fun y hy => lt_of_not_ge fun h =>
      hy.1.not_ge (hg ⟨⟨hx.1.trans hy.1.le, hy.2⟩, h⟩)

lemma Pos.leg_cross (hm : m.Pos) (hv : v ≤ 1) (hs : s < 0)
    (he : m.angle D (m.flow (m.launch D 0 v) s) = m.theta D)
    (ha : ∀ x ∈ Ioc s 0, m.angle D (m.flow (m.launch D 0 v) x) < m.theta D) :
    m.Leg D (m.flow (m.launch D 0 v) s).v v := by
  let z := m.launch D 0 v
  have hz : m.Running z := hm.running_launch D v
  have hv0 : (m.flow z 0).v ≤ 1 := by rw [flow_zero]; exact hv
  have hd : m.Contact D (m.flow z 0) := by rw [flow_zero]; exact m.contact_launch ..
  have hθ := (m.ang_eq_theta D _).mp he
  have hu := (hz.flow s).euler_v hθ
  refine Or.inr ⟨hu, s, hs, ?_, ?_⟩
  · refine (hz.flow s).cross hθ (hz.forced hs hd ?_ hu.1.le hv0).2
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h
    · exact he.le
    · exact (ha x ⟨h, hx.2⟩).le
  · exact fun x hx => hz.forced_inbound hx.2 hd
      (fun y hy => ha y ⟨hx.1.trans_le hy.1, hy.2⟩)
      (hu.1.trans (hz.v_lt hx.1)).le hv0

lemma Pos.side_no_leg (hm : m.Pos) (hv : v ≤ 1)
    (hn : ¬ ∃ u, m.Leg D u v) (ht : t ≤ 0) :
    m.angle D (m.flow (m.launch D 0 v) t) < m.theta D := by
  have hz := hm.running_launch D v
  by_contra! hge
  obtain ⟨s, hs, he, ha⟩ := last_above (hz.cont_angle D) ht hge
    (by rw [flow_zero, angle_launch]; exact hm.theta_pos D)
  exact hn ⟨_, hm.leg_cross hv hs.2 he ha⟩

lemma Pos.inbound_no_leg (hm : m.Pos) (hv : v ≤ 1)
    (hn : ¬ ∃ u, m.Leg D u v) (ht : t < 0)
    (h : -1 ≤ (m.flow (m.launch D 0 v) t).v) :
    m.Inbound D (m.flow (m.launch D 0 v) t) := by
  refine (hm.running_launch D v).forced_inbound ht ?_
    (fun x hx => hm.side_no_leg hv hn hx.2) h ?_
  · rw [flow_zero]; exact m.contact_launch ..
  · rw [flow_zero]; exact hv

lemma Pos.growth_no_leg (hm : m.Pos) (hv : v ≤ 1)
    (hn : ¬ ∃ u, m.Leg D u v) :
    Tendsto (fun t => (m.flow (m.launch D 0 v).rev t).v) atTop atTop := by
  let z := m.launch D 0 v
  have hz : m.Running z := hm.running_launch D v
  rcases hz.rev.radial_cases hz.rev.zero with h | ⟨L, he, hL⟩
  · exact h
  change m.ToEuler z.rev L at he
  have hh : -v < L := he.start_lt hz.rev
  have h1 : L = 1 := by est [hv, hh, hL]
  subst L
  have he' := he.rev hz.rev.toValid
  rw [State.rev_rev] at he'
  exact (hn ⟨-1, Or.inl ⟨rfl, he', fun t ht =>
    hm.inbound_no_leg hv hn ht (he'.v_lt hz t).le⟩⟩).elim

include e

lemma Pos.leg_of_contact (hm : m.Pos) (hv : v ∈ Icc (m.tip D) 1) :
    ∃ u, m.Leg D u v := by
  have htip := hm.leg_tip e D
  rcases hv.1.eq_or_lt with he | h
  · rw [← he]; exact ⟨_, htip⟩
  by_contra hn
  let z := m.launch D 0 v
  have hz : m.Running z := hm.running_launch D v
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop 0).and
    ((hm.growth_no_leg hv.2 hn).eventually (eventually_gt_atTop 1))).exists
  have hv0 : (m.flow z 0).v = v := by rw [flow_zero]; rfl
  have ht'' : (m.flow z (-t)).v < -1 := by
    change 1 < (m.flow z.rev t).v at ht'
    rw [hz.flow_rev, State.v_rev] at ht'
    exact lt_neg.mp ht'
  obtain ⟨s, hs, he⟩ := intermediate_value_Ioo (neg_nonpos.mpr ht)
    hz.cont_v.continuousOn ⟨ht'', ((hm.lt_tip e D).trans h).trans_eq hv0.symm⟩
  have hi : ∀ x ∈ Ico s 0, m.Inbound D (m.flow z x) :=
    fun x hx => hm.inbound_no_leg hv.2 hn hx.2
      (he.ge.trans (hz.strict.monotone hx.1))
  obtain ⟨f, hf⟩ := htip.profile hm
  -- Compare with the profile from velocity −1 up to contact.
  have hc : ContinuousOn (fun x => f (m.angle D (m.flow z x))) (Icc s 0) :=
    hf.continuous.comp (hz.cont_angle D).continuousOn
      (fun x hx => ⟨(hz.flow x).angle_nonneg D, (hm.side_no_leg hv.2 hn hx.2).le⟩)
  have h0 : f (m.angle D (m.flow z 0)) < (m.flow z 0).v := by
    rw [hv0, flow_zero, angle_launch, hf.wall]; exact h
  obtain ⟨x, hx, he⟩ := ivt_compare hs.2.le hz.cont_v.continuousOn hc
    (he.trans_lt (hf.bounds (hi s ⟨le_rfl, hs.2⟩).angle_mem).1) h0
  have hr := hm.launch_reaches hx.2
    (fun y hy => hi y ⟨(hx.1.trans hy.1).le, hy.2⟩)
  exact h.ne' (hf.match_state (hz.flow x) (hi x ⟨hx.1.le, hx.2⟩) hr he)

omit e

/-! ## Threshold at contact -/

/-- Hyperbolic end staying on the given side. -/
structure Exits (m : Wedge) (D : Wall) (z : State) : Prop where
  hyper : m.Hyper D z
  side {t : ℝ} (ht : 0 ≤ t) : m.angle D (m.flow z t) < m.theta D

/-- End asymptotic to E+, with no further contacts. -/
structure Climbs (m : Wedge) (D : Wall) (z : State) : Prop where
  toEuler : m.ToEuler z 1
  inbound {t : ℝ} (ht : 0 < t) : m.Inbound D (m.flow z t).rev

include e

lemma Pos.climbs_tip (hm : m.Pos) (D : Wall) :
    m.Climbs D (m.launch D 0 (-m.tip D)) := by
  have hz := hm.valid_launch D 0 (m.tip D)
  obtain ⟨he, hi⟩ := (hm.leg_tip e D).minus
  rw [← rev_launch]
  refine ⟨he.rev hz, fun {t} ht => ?_⟩
  rw [hz.flow_rev, State.rev_rev]
  exact hi _ (neg_lt_zero.mpr ht)

lemma Pos.exits (hm : m.Pos) (hv : -m.tip D < v) :
    m.Exits D (m.launch D 0 v) := by
  have hlow : -v ≤ 1 := by est [hv, hm.tip_neg e D]
  have hn : ¬ ∃ u, m.Leg D u (-v) := by
    rintro ⟨_, h⟩
    est [hv, h.tip_le e hm]
  let z := m.launch D 0 (-v)
  have hz : m.Running z := hm.running_launch D _
  have hs (t : ℝ) (ht : 0 ≤ t) :
      m.angle D (m.flow z.rev t) < m.theta D := by
    rw [hz.flow_rev, angle_rev]
    exact hm.side_no_leg hlow hn (neg_nonpos.mpr ht)
  have he : z.rev = m.launch D 0 v := by rw [rev_launch, neg_neg]
  rw [← he]
  obtain ⟨t, ht, hv⟩ := ((eventually_ge_atTop 0).and
    ((hm.growth_no_leg hlow hn).eventually (eventually_ge_atTop 1))).exists
  have hy := hz.rev.flow t
  exact ⟨(hz.rev.hyper_flow D t).mp (hy.zero_exit hy.zero hv (hs t ht)).1, hs _⟩

lemma Pos.leg_outp (hm : m.Pos) (hv : v ∈ Icc (-1) (-m.tip D)) :
    m.Leg D (-(m.outp D v)) (-v) :=
  m.outp_spec (hm.leg_of_contact e ⟨le_neg.mp hv.2, neg_le.mp hv.1⟩)

lemma Pos.mono_outp (hm : m.Pos) (D : Wall) :
    StrictMonoOn (m.outp D) (Icc (-1) (-m.tip D)) :=
  fun _ hv _ hv' h => neg_lt_neg_iff.mp
    (((hm.leg_outp e hv').lt_iff e hm (hm.leg_outp e hv)).mp (neg_lt_neg h))

lemma Pos.tip_interval (hm : m.Pos) (D : Wall) :
    m.tip D ∈ Ico (-1) (-m.tip D) := ⟨(hm.lt_tip e D).le, hm.tip_lt e D⟩

lemma Pos.right_interval (hm : m.Pos) (D : Wall) :
    -m.tip D ∈ Icc (-1) (-m.tip D) := ⟨by est [hm.tip_neg e D], le_rfl⟩

lemma Pos.outp_tip (hm : m.Pos) (D : Wall) : m.outp D (-m.tip D) = 1 := by
  have h : m.Leg D (-1) (- -m.tip D) := by rw [neg_neg]; exact hm.leg_tip e D
  rw [h.outp, neg_neg]

lemma Pos.outp_mem (hm : m.Pos) (hv : v ∈ Ico (-1) (-m.tip D)) :
    m.outp D v ∈ Ioo (-1) 1 := by
  have h := Ico_subset_Icc_self hv
  exact ⟨neg_lt.mp (hm.leg_outp e h).mem.2, (hm.mono_outp e D h
    (hm.right_interval e D) hv.2).trans_eq (hm.outp_tip e D)⟩

omit e

lemma Leg.outbound (h : m.Leg D (-u) (-v)) (hm : m.Pos) (hu : u < 1) :
    ∃ t, 0 < t ∧ m.flow (m.launch D 0 v) t = m.cross D.other u ∧
      ∀ s ∈ Ioo 0 t, m.Inbound D (m.flow (m.launch D 0 v) s).rev := by
  obtain ⟨t, ht, he, hi⟩ := h.finite (neg_lt_neg hu)
  have hz := hm.valid_launch D 0 v
  rw [← rev_launch] at he hi
  rw [hz.flow_rev] at he
  refine ⟨-t, neg_pos.mpr ht, ?_, fun s hs => ?_⟩
  · rw [← State.rev_rev (m.flow _ _), he, rev_cross, neg_neg]
  · have hi := hi (-s) ⟨lt_neg.mp hs.2, neg_lt_zero.mpr hs.1⟩
    rwa [hz.flow_rev, neg_neg] at hi

/-! ## Passage algebra (including separatrix limits) -/

@[expose] def Passage (m : Wedge) (D : Wall) (u v : ℝ) : Prop :=
  ∃ x, m.Leg D u x ∧ m.Leg D (-v) (-x)

namespace Passage

variable (h : m.Passage D u v)
include h

lemma rev : m.Passage D (-v) (-u) := by
  obtain ⟨x, hi, ho⟩ := h
  exact ⟨-x, ho, by rwa [neg_neg, neg_neg]⟩

lemma left_mem : u ∈ Ico (-1) 1 := by
  obtain ⟨_, hi, _⟩ := h
  exact hi.mem

lemma right_mem : v ∈ Ioc (-1) 1 :=
  ⟨neg_lt.mp h.rev.left_mem.2, neg_le_neg_iff.mp h.rev.left_mem.1⟩

lemma lt (hm : m.Pos) : u < v := by
  obtain ⟨_, hi, ho⟩ := h
  exact (hi.lt hm).trans (neg_lt_neg_iff.mp (ho.lt hm))

include e

lemma legs (hm : m.Pos) :
    m.Leg D u (m.inp D u) ∧ m.Leg D (-v) (-(m.inp D u)) := by
  obtain ⟨_, hi, ho⟩ := h
  rw [hi.inp e hm]
  exact ⟨hi, ho⟩

lemma eq_pass (hm : m.Pos) : v = m.pass D u := by
  rw [pass, (h.legs e hm).2.outp, neg_neg]

lemma lt_iff (hm : m.Pos) (h' : m.Passage D u' v') : v < v' ↔ u < u' := by
  obtain ⟨_, hi, ho⟩ := h
  obtain ⟨_, hi', ho'⟩ := h'
  rw [← neg_lt_neg_iff, ← ho'.lt_iff e hm ho, neg_lt_neg_iff, hi.lt_iff e hm hi']

lemma le_iff (hm : m.Pos) (h' : m.Passage D u' v') : v ≤ v' ↔ u ≤ u' := by
  rw [← not_lt, h'.lt_iff e hm h, not_lt]

end Passage

include e

lemma Pos.first_mem (hm : m.Pos) (D : Wall) : m.first D ∈ Ioo (-1) 1 :=
  hm.outp_mem e (hm.tip_interval e D)

lemma Pos.passage_first (hm : m.Pos) (D : Wall) : m.Passage D (-1) (m.first D) :=
  ⟨m.tip D, hm.leg_tip e D, hm.leg_outp e (Ico_subset_Icc_self (hm.tip_interval e D))⟩

lemma Pos.passage_threshold (hm : m.Pos) (D : Wall) :
    m.Passage D (-m.first D) 1 := by
  simpa only [neg_neg] using (hm.passage_first e D).rev

lemma Pos.leg_threshold (hm : m.Pos) (D : Wall) :
    m.Leg D (-m.first D) (-m.tip D) :=
  ((hm.passage_first e D).legs e hm).2

lemma Leg.threshold_lt (h : m.Leg D u v) (hm : m.Pos) :
    v < -m.tip D ↔ u < -m.first D :=
  h.lt_iff e hm (hm.leg_threshold e D)

lemma Leg.threshold_le (h : m.Leg D u v) (hm : m.Pos) :
    v ≤ -m.tip D ↔ u ≤ -m.first D :=
  h.le_iff e hm (hm.leg_threshold e D)

lemma Leg.passage (h : m.Leg D u v) (hm : m.Pos) (hu : u ≤ -m.first D) :
    m.Passage D u (m.outp D v) :=
  ⟨v, h, hm.leg_outp e ⟨h.mem.1.trans (h.lt hm).le, (h.threshold_le e hm).mpr hu⟩⟩

lemma Passage.complete_iff (h : m.Passage D u v) (hm : m.Pos) :
    v < 1 ↔ u < -m.first D :=
  h.lt_iff e hm (hm.passage_threshold e D)

lemma Passage.threshold (h : m.Passage D u v) (hm : m.Pos) :
    u ≤ -m.first D :=
  (h.le_iff e hm (hm.passage_threshold e D)).mp h.right_mem.2

lemma Pos.passage (hm : m.Pos) (hu : u ∈ Icc (-1) (-m.first D)) :
    m.Passage D u (m.pass D u) := by
  have hu' : u < 1 := hu.2.trans_lt (neg_lt.mp (hm.first_mem e D).1)
  exact (hm.leg e D ⟨hu.1, hu'⟩).passage e hm hu.2

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
