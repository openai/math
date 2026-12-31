module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Tails
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Inbound legs

Consider a trajectory strictly between Euler and one of the walls,
heading towards this wall. At zero energy, it will reach the wall.
In particular a crossing from Euler yields a leg of the passage,
from Euler to contact. There is also the separatrix leg starting at
Euler asymptotically, obtained from the Euler ejection theory.

Here we develop basic lemmas of existence and uniqueness for legs.
We include the fact that these separatrices exactly exhaust all
nonconstant unstable branches.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Set Filter Real Auxiliary
open scoped Topology
variable {m : Wedge} {D : Wall} {z y : State} {s t u v : ℝ}

/-! ## Angular geometry and the Euler section -/

section
variable (m D)

noncomputable abbrev angle (z : State) := m.ang D z.theta

lemma ang_injective : Function.Injective (m.ang D) :=
  Function.LeftInverse.injective (m.ang_ang D)

@[simp] lemma ang_eq_theta (x : ℝ) :
    m.ang D x = m.theta D ↔ x = m.theta .A := by
  rw [← m.ang_theta D, (m.ang_injective D).eq_iff]

lemma interior_iff_angle : m.Interior z ↔ m.angle D z ∈ Ioo 0 m.alpha := by
  refine ⟨m.ang_mem_Ioo D, fun h => ?_⟩
  simpa only [Interior, angle, ang_ang] using m.ang_mem_Ioo D h

lemma continuous_angle : Continuous (m.angle D) :=
  (continuous_iff_continuousAt.mpr (fun _ =>
    (m.hasDerivAt_ang D _).continuousAt)).comp State.continuous_theta

@[simp] lemma angle_rev (z : State) : m.angle D z.rev = m.angle D z := rfl
@[simp] lemma angle_euler (u : ℝ) : m.angle D (m.euler u) = m.theta D := m.ang_theta D
@[simp] lemma angle_launch (q v : ℝ) :
    m.angle D (m.launch D q v) = 0 := m.contact_launch D q v

@[simp] lemma theta_cross (u : ℝ) : (m.cross D u).theta = m.theta .A := rfl
@[simp] lemma v_cross (u : ℝ) : (m.cross D u).v = u := rfl
@[simp] lemma q_cross (u : ℝ) : (m.cross D u).q = 0 := rfl

lemma n_cross (u : ℝ) : (m.cross D u).n =
    -D.sgn * (m.reg (m.theta .A) * √(1 - u^2)) := rfl

@[simp] lemma angle_cross (F : Wall) (u : ℝ) :
    m.angle D (m.cross F u) = m.theta D := m.ang_theta D

@[simp] lemma rev_cross (u : ℝ) : (m.cross D u).rev = m.cross D.other (-u) := by
  refine State.ext rfl rfl rfl ?_
  simp only [State.n_rev, n_cross, Wall.sgn_other, neg_sq, neg_neg, neg_mul]

lemma not_inbound_cross (F : Wall) (u : ℝ) :
    ¬ m.Inbound D (m.cross F u) :=
  fun h => h.side.ne (m.angle_cross D F u)

end

lemma Valid.angle_nonneg (hz : m.Valid z) (D : Wall) :
    0 ≤ m.angle D z := (m.ang_mem_Icc D hz.theta_mem).1

lemma Interior.angle_pos (hi : m.Interior z) (D : Wall) :
    0 < m.angle D z := (m.ang_mem_Ioo D hi).1

lemma Inbound.angle_mem (h : m.Inbound D z) :
    m.angle D z ∈ Ioo 0 (m.theta D) :=
  ⟨h.interior.angle_pos D, h.side⟩

lemma Pos.running_launch (hm : m.Pos) (D : Wall) (v : ℝ) :
    m.Running (m.launch D 0 v) :=
  (hm.valid_launch D 0 v).running rfl
    (lt_of_eq_of_lt (m.angle_launch D 0 v) (hm.theta_pos D))

lemma Pos.interior_cross (hm : m.Pos) (D : Wall) (u : ℝ) :
    m.Interior (m.cross D u) := hm.theta_mem .A

lemma Pos.w_cross (hm : m.Pos) (D : Wall) (u : ℝ) :
    m.w (m.cross D u) = -D.sgn * √(1 - u^2) := by
  rw [w, n_cross, theta_cross]
  est [hm.reg_pos (hm.theta_mem .A)]

lemma Pos.heading_cross (hm : m.Pos) (D : Wall) (hu : u ∈ Ioo (-1) 1) :
    D.sgn * (m.cross D u).n < 0 := by
  rw [n_cross]
  est [hu.1, hu.2, hm.reg_pos (hm.theta_mem .A), D.sgn_sq]

lemma Pos.running_cross (hm : m.Pos) (D : Wall) (hu : u ∈ Ioo (-1) 1) :
    m.Running (m.cross D u) := by
  refine ⟨?_, rfl, fun h => ?_⟩
  · rw [hm.valid_iff_energy (hm.interior_cross D u), q_cross,
        v_cross, theta_cross, hm.w_cross, add_zero]
    change _ = m.star / m.star
    est [hu.1, hu.2, D.sgn_sq, hm.star_pos]
  · have H := hm.heading_cross D hu
    rw [h, n_euler, mul_zero] at H
    exact lt_irrefl _ H

lemma Running.energy_zero (hz : m.Running z) (hi : m.Interior z) :
    z.v ^ 2 + (m.w z)^2 = m.V z.theta / m.star := by
  rw [hz.energy hi, hz.zero, add_zero]

lemma Running.n_ne (hz : m.Running z) (hi : m.Interior z) (hv : z.v ∈ Icc (-1) 1) :
    z.n ≠ 0 := by
  intro hn
  have hne : z.theta ≠ m.theta .A := fun he =>
    hz.ne (State.ext hz.zero he rfl hn)
  have hw : m.w z = 0 := by rw [w, hn, zero_div]
  est [hw, hv.1, hv.2, hz.energy_zero hi, hz.pos.star_pos, hz.pos.star_lt hi hne]

lemma Running.euler_v (hz : m.Running z) (he : z.theta = m.theta .A) :
    z.v ∈ Ioo (-1) 1 := by
  have hw : m.w z ≠ 0 := by
    intro h
    have hi : m.Interior z := by rw [Interior, he]; exact hz.pos.theta_mem .A
    exact hz.ne (State.ext hz.zero he rfl (by
      rw [← hi.reg_mul_w hz.pos, h, mul_zero, n_euler]))
  constructor <;> est [hw, hz.energy_euler hz.zero he]

lemma Running.eq_of_angle (hz : m.Running z) (hy : m.Running y)
    (hn : D.sgn * z.n < 0) (hm : D.sgn * y.n < 0)
    (hx : m.angle D z = m.angle D y) (hv : z.v = y.v) : z = y := by
  have he := m.ang_injective D hx
  refine State.ext (hz.zero.trans hy.zero.symm) he hv ?_
  have hs : z.n ^ 2 = y.n ^ 2 := by
    rw [hz.sq, hy.sq, Wedge.u, Wedge.u, he, hv, hz.zero, hy.zero]
  est [hs, hn, hm]

lemma Running.cross (hz : m.Running z) (he : z.theta = m.theta .A)
    (hn : D.sgn * z.n < 0) : z = m.cross D z.v := by
  have hv := hz.euler_v he
  refine hz.eq_of_angle (hz.pos.running_cross D hv) hn
    (hz.pos.heading_cross D hv) ?_ rfl
  exact congrArg (m.ang D) he

/-! ## Inbound propagation -/

lemma Valid.cont_angle (hz : m.Valid z) (D : Wall) :
    Continuous (fun t => m.angle D (m.flow z t)) :=
  (m.continuous_angle D).comp hz.continuous_flow

lemma Valid.deriv_angle (hz : m.Valid z) (D : Wall) (t : ℝ) :
    HasDerivAt (fun s => m.angle D (m.flow z s))
      ((m.flow z t).slow * (D.sgn * (m.flow z t).n)) t := by
  rw [mul_left_comm]
  exact (m.hasDerivAt_ang D _).comp _ (hz.hasDerivAt_theta t)

lemma Auxiliary.right_lt {f : ℝ → ℝ} (hf : HasDerivAt f v t) (hv : v < 0) :
    ∀ᶠ s in 𝓝[>] t, f s < f t :=
  (right_gt hf.neg (neg_pos.mpr hv)).mono fun _ h => neg_lt_neg_iff.mp h

lemma Auxiliary.left_gt {f : ℝ → ℝ} (hf : HasDerivAt f v t) (hv : v < 0) :
    ∀ᶠ s in 𝓝[<] t, f t < f s :=
  (left_lt hf.neg (neg_pos.mpr hv)).mono fun _ h => neg_lt_neg_iff.mp h

lemma isOpen_inbound (m : Wedge) (D : Wall) : IsOpen {z | m.Inbound D z} := by
  have ha := isOpen_lt (m.continuous_angle D) (continuous_const (y := m.theta D))
  have hb := isOpen_lt (State.continuous_n.const_mul D.sgn)
    (continuous_const (y := 0))
  convert m.isOpen_interior.inter (ha.inter hb) using 1
  exact Set.ext fun _ => ⟨fun h => ⟨h.interior, h.side, h.heading⟩,
    fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma Valid.inbound_angle_lt (hz : m.Valid z) (hst : s < t)
    (hi : ∀ x ∈ Ioo s t, m.Inbound D (m.flow z x)) :
    m.angle D (m.flow z t) < m.angle D (m.flow z s) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc s t)
    (hz.cont_angle D).continuousOn ?_ ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
  rw [interior_Icc]
  intro x hx
  rw [(hz.deriv_angle D x).deriv]
  exact mul_neg_of_pos_of_neg (State.slow_pos _) (hi x hx).heading

lemma Valid.inbound_right (hz : m.Valid z) (hs : m.angle D z ≤ m.theta D)
    (hn : D.sgn * z.n < 0) : ∀ᶠ t in 𝓝[>] 0, m.Inbound D (m.flow z t) := by
  have hd := hz.deriv_angle D 0
  rw [flow_zero] at hd
  have hr := right_lt hd (mul_neg_of_pos_of_neg z.slow_pos hn)
  rw [flow_zero] at hr
  have hc := (hz.hasDerivAt_n 0).continuousAt.const_mul D.sgn
  have hev := hc.eventually_lt continuousAt_const (by rwa [flow_zero])
  filter_upwards [hr, hev.filter_mono nhdsWithin_le_nhds,
    hz.eventually_interior 0 |>.filter_mono (nhdsGT_le_nhdsNE _)] with t hx hy hi
  exact ⟨hi, hx.trans_le hs, hy⟩

lemma Valid.n_turn (hz : m.Valid z) (hi : m.Interior z)
    (hs : m.angle D z < m.theta D) (hn : D.sgn * z.n = 0) :
    D.sgn * (m.field z).n < 0 := by
  have hw : m.w z = 0 := by
    rw [w, show z.n = 0 by est [D.sgn_sq, hn], zero_div]
  rw [hz.field_n hi, hw]
  est [hz.pos.reg_pos hi, hz.rate_pos hi, hz.pos.V'_neg_side D hi hs, hz.pos.star_pos]

lemma Valid.contact_boundary (hz : m.Valid z) (hst : s < t)
    (hi : ∀ x ∈ Ico s t, m.Inbound D (m.flow z x))
    (ht : ¬ m.Inbound D (m.flow z t)) :
    m.Contact D (m.flow z t) := by
  have hs : m.angle D (m.flow z t) < m.theta D :=
    (hz.inbound_angle_lt hst (fun x hx => hi x ⟨hx.1.le, hx.2⟩)).trans
      (hi s ⟨le_rfl, hst⟩).side
  rcases (hz.flow t).angle_nonneg D |>.eq_or_lt with he | hp
  · exact he.symm
  have hi' := (m.interior_iff_angle D).mpr ⟨hp, hs.trans (hz.pos.theta_lt D)⟩
  have hd := (hz.hasDerivAt_n t).const_mul D.sgn
  rcases boundary hst hd.continuousAt (fun x hx => (hi x hx).heading) |>.lt_or_eq with h | h
  · exact absurd ⟨hi', hs, h⟩ ht
  · exact absurd (boundary_deriv hst hd (fun x hx => (hi x hx).heading.le.trans h.ge))
      ((hz.flow t).n_turn hi' hs h).not_ge

lemma Valid.inbound_first (hz : m.Valid z) (hs : m.angle D z ≤ m.theta D)
    (hn : D.sgn * z.n < 0) (ht : 0 < t) (hf : ¬ m.Inbound D (m.flow z t)) :
    ∃ x ∈ Ioc 0 t, m.Contact D (m.flow z x) ∧
      ∀ y ∈ Ioo 0 x, m.Inbound D (m.flow z y) := by
  obtain ⟨a, ha, he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hz.inbound_right hs hn)
  have hat : a < t := lt_of_not_ge fun h => hf (he ⟨ht, h⟩)
  have hop : IsOpen {y | m.Inbound D (m.flow z y)} :=
    (m.isOpen_inbound D).preimage hz.continuous_flow
  obtain ⟨x, hx, hb, hi⟩ := first_fail hop hat.le (he ⟨ha, le_rfl⟩) hf
  refine ⟨x, ⟨lt_trans ha hx.1, hx.2⟩, hz.contact_boundary hx.1 hi hb, fun y hy => ?_⟩
  rcases le_total a y with h | h
  · exact hi y ⟨h, hy.2⟩
  · exact he ⟨hy.1, h⟩

lemma FromMinus.flow (he : m.FromMinus z) (hz : m.Valid z) (t : ℝ) :
    m.FromMinus (m.flow z t) := by
  unfold FromMinus at *
  exact (he.comp (tendsto_atBot_add_const_left _ t tendsto_id)).congr (hz.flow_add t)

lemma FromMinus.rev (he : m.FromMinus z) (hz : m.Valid z) :
    m.ToEuler z.rev 1 := by
  unfold FromMinus at he
  have h := (State.continuous_rev.tendsto _).comp (he.comp tendsto_neg_atTop_atBot)
  rw [rev_euler, neg_neg] at h
  exact h.congr fun t => (hz.flow_rev t).symm

lemma ToEuler.rev (he : m.ToEuler z 1) (hz : m.Valid z) :
    m.FromMinus z.rev := by
  unfold ToEuler at he
  have h := (State.continuous_rev.tendsto _).comp (he.comp tendsto_neg_atBot_atTop)
  rw [rev_euler] at h
  exact h.congr fun t => (hz.flow_rev t).symm

lemma FromMinus.R (he : m.FromMinus z) (hz : m.Valid z) :
    Tendsto (m.R z) atBot atTop := by
  have h := ((he.rev hz).R hz.rev).comp tendsto_neg_atBot_atTop
  exact h.congr fun t => (hz.R_rev (-t)).trans (by rw [neg_neg])

lemma FromMinus.start_lt (he : m.FromMinus z) (hz : m.Running z) :
    -1 < z.v := neg_lt.mp ((he.rev hz.toValid).start_lt hz.rev)

lemma Running.launch_eq (hz : m.Running z) (hd : m.Contact D z) :
    m.launch D 0 z.v = z := by
  rw [← hz.zero]
  exact hz.toValid.launch_eq hd

/-! ## Reaching contact, legs from Euler crossings -/

/-- Running to a first contact, and recording its velocity. -/
@[expose] def Reaches (m : Wedge) (D : Wall) (z : State) (v : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ m.flow z t = m.launch D 0 v ∧
    ∀ x ∈ Ioo 0 t, m.Inbound D (m.flow z x)

lemma Running.reaches (hz : m.Running z) (hs : m.angle D z ≤ m.theta D)
    (hn : D.sgn * z.n < 0) : ∃ v, m.Reaches D z v := by
  by_cases hi : ∀ t, 0 < t → m.Inbound D (m.flow z t)
  · obtain ⟨L, he⟩ := hz.euler_of_no_contact hz.zero
      ((eventually_gt_atTop 0).mono fun t ht => (hi t ht).interior)
    have he' := ((m.continuous_angle D).tendsto _).comp he
    rw [angle_euler] at he'
    have he'' : m.theta D ≤ m.angle D (m.flow z 1) := by
      apply le_of_tendsto he'
      filter_upwards [eventually_gt_atTop 1] with t ht
      exact (hz.inbound_angle_lt ht (fun x hx => hi x (zero_lt_one.trans hx.1))).le
    exact absurd he'' (hi 1 zero_lt_one).side.not_ge
  push Not at hi
  obtain ⟨t, ht, hf⟩ := hi
  obtain ⟨x, hx, hd, hi⟩ := hz.inbound_first hs hn ht hf
  exact ⟨_, x, hx.1, ((hz.flow x).launch_eq hd).symm, hi⟩

lemma Reaches.unique (hu : m.Reaches D z u) (hv : m.Reaches D z v) : u = v := by
  obtain ⟨s, hs, hd, hi⟩ := hu
  obtain ⟨t, ht, hd', hi'⟩ := hv
  rcases lt_trichotomy s t with h | rfl | h
  · exact absurd (by rw [hd]; exact m.contact_launch ..)
      ((hi' s ⟨hs, h⟩).interior.not_contact D)
  · exact congrArg State.v (hd.symm.trans hd')
  · exact absurd (by rw [hd']; exact m.contact_launch ..)
      ((hi t ⟨ht, h⟩).interior.not_contact D)

lemma Valid.reaches (hz : m.Valid z) (hst : s < t)
    (hd : m.flow z t = m.launch D 0 v)
    (hi : ∀ x ∈ Ioo s t, m.Inbound D (m.flow z x)) :
    m.Reaches D (m.flow z s) v := by
  refine ⟨t-s, sub_pos.mpr hst, ?_, fun x hx => ?_⟩
  · rw [← hz.flow_add, add_sub_cancel, hd]
  · rw [← hz.flow_add]
    exact hi _ ⟨by est [hx.1], by est [hx.2]⟩

lemma Pos.launch_reaches (hm : m.Pos) (hs : s < 0)
    (hi : ∀ x ∈ Ioo s 0, m.Inbound D (m.flow (m.launch D 0 v) x)) :
    m.Reaches D (m.flow (m.launch D 0 v) s) v :=
  (hm.valid_launch D 0 v).reaches hs (m.flow_zero _) hi

lemma Reaches.leg (h : m.Reaches D (m.cross D u) v)
    (hm : m.Pos) (hu : u ∈ Ioo (-1) 1) : m.Leg D u v := by
  obtain ⟨t, ht, he, hi⟩ := h
  have hz := hm.running_cross D hu
  refine Or.inr ⟨hu, -t, neg_lt_zero.mpr ht, ?_, fun s hs => ?_⟩
  · rw [← he, hz.flow_neg]
  · rw [← he, ← hz.flow_add]
    exact hi _ ⟨by est [hs.1], by est [hs.2]⟩

lemma Pos.leg_finite (hm : m.Pos) (D : Wall) (hu : u ∈ Ioo (-1) 1) :
    m.Leg D u (m.inp D u) := by
  obtain ⟨v, h⟩ := (hm.running_cross D hu).reaches
    (m.angle_cross D D u).le (hm.heading_cross D hu)
  exact m.inp_spec ⟨v, h.leg hm hu⟩

lemma Leg.mem (h : m.Leg D u v) : u ∈ Ico (-1) 1 := by
  rcases h with ⟨rfl, _⟩ | ⟨hu, _⟩
  · exact ⟨le_rfl, by est⟩
  · exact ⟨hu.1.le, hu.2⟩

lemma Leg.minus (h : m.Leg D (-1) v) :
    m.FromMinus (m.launch D 0 v) ∧ ∀ t, t < 0 → m.Inbound D (m.flow (m.launch D 0 v) t) :=
  h.elim (fun ha => ha.2) (fun hb => absurd hb.1.1 (lt_irrefl _))

lemma Leg.finite (h : m.Leg D u v) (hu : -1 < u) :
    ∃ s < 0, m.flow (m.launch D 0 v) s = m.cross D u ∧
      ∀ t ∈ Ioo s 0, m.Inbound D (m.flow (m.launch D 0 v) t) :=
  (h.resolve_left (fun ha => hu.ne' ha.1)).2

lemma Running.v_lt (hz : m.Running z) (hst : s < t) :
    (m.flow z s).v < (m.flow z t).v := hz.strict hst

lemma Leg.lt (h : m.Leg D u v) (hm : m.Pos) : u < v := by
  have hz := hm.running_launch D v
  rcases h with ⟨rfl, he, _⟩ | ⟨_, s, hs, he, _⟩
  · exact he.start_lt hz
  · have h := hz.v_lt hs
    rw [he, flow_zero] at h
    exact h

lemma Leg.reaches (h : m.Leg D u v) (hm : m.Pos) (hu : -1 < u) :
    m.Reaches D (m.cross D u) v := by
  obtain ⟨s, hs, he, hi⟩ := h.finite hu
  rw [← he]
  exact hm.launch_reaches hs hi

lemma Leg.left_unique {u' : ℝ} (h : m.Leg D u v) (h' : m.Leg D u' v) :
    u = u' := by
  rcases h with ⟨rfl, _, hi⟩ | ⟨_, s, hs, he, hi⟩ <;>
    rcases h' with ⟨rfl, _, hi'⟩ | ⟨_, t, ht, he', hi'⟩
  · rfl
  · exact absurd (he' ▸ hi t ht) (m.not_inbound_cross D D u')
  · exact absurd (he ▸ hi' s hs) (m.not_inbound_cross D D u)
  · rcases lt_trichotomy s t with h | rfl | h
    · exact absurd (he' ▸ hi t ⟨h, ht⟩) (m.not_inbound_cross D D u')
    · exact congrArg State.v (he.symm.trans he')
    · exact absurd (he ▸ hi' s ⟨h, hs⟩) (m.not_inbound_cross D D u)

lemma Leg.outp (h : m.Leg D u (-v)) : m.outp D v = -u := by
  rw [(h.left_unique (m.outp_spec ⟨_, h⟩)), neg_neg]

/-! ## Separatrix legs -/

/-- A state on the initial inbound interval, before the first contact
from the collapsing Euler point. -/
structure Initial (m : Wedge) (D : Wall) (z : State) : Prop where
  running : m.Running z
  minus : m.FromMinus z
  inbound : ∀ t, t ≤ 0 → m.Inbound D (m.flow z t)

lemma Initial.start (h : m.Initial D z) : m.Inbound D z := by
  simpa only [flow_zero] using h.inbound 0 le_rfl

lemma Initial.leg (h : m.Initial D z) :
    ∃ v, m.Leg D (-1) v ∧ m.Reaches D z v := by
  have hz := h.running
  obtain ⟨v, hr⟩ := hz.reaches h.start.side.le h.start.heading
  refine ⟨v, Or.inl ⟨rfl, ?_, ?_⟩, hr⟩
  · obtain ⟨t, _, he, _⟩ := hr
    rw [← he]
    exact h.minus.flow hz.toValid t
  · obtain ⟨t, _, he, hi⟩ := hr
    intro s hs
    rw [← he, ← hz.flow_add]
    rcases le_or_gt (t+s) 0 with hb | hb
    · exact h.inbound _ hb
    · exact hi _ ⟨hb, by est [hs]⟩

lemma Leg.initial (h : m.Leg D (-1) v) (hm : m.Pos) (ht : t < 0) :
    m.Initial D (m.flow (m.launch D 0 v) t) := by
  have hz := hm.running_launch D v
  refine ⟨hz.flow t, h.minus.1.flow hz.toValid t, fun s hs => ?_⟩
  rw [← hz.flow_add]
  exact h.minus.2 _ (by est [ht, hs])

section Arms
variable (e : EjectionSpec) {q B : ℝ} {X : ArmSide}
include e

lemma exists_signed_small (hm : m.Pos) (D : Wall) (X : ArmSide) :
    ∃ B : ℝ, arms.Small X m 0 B ∧ 0 < D.sgn * B := by
  have hc : Continuous (fun b : ℝ => (m, (0:ℝ), D.sgn * b)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_id.const_mul D.sgn))
  have ht := hc.tendsto 0
  rw [mul_zero] at ht
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := eventually_mem_nhdsWithin
  obtain ⟨b, hb, hs⟩ := (hpos.and
      ((ht.mono_left nhdsWithin_le_nhds).eventually
        (e.eventually_small (e.zero X hm)))).exists
  exact ⟨D.sgn * b, hs, by est [D.sgn_sq, hb]⟩

lemma arm_side (h : arms.Small X m q B) (D : Wall) :
    m.angle D (arms.arm X m q B) < m.theta D ↔ 0 < D.sgn * B := by
  rw [angle, e.theta_eq h, ← m.ang_theta D]
  cases D
  · rw [ang_A, ang_A, Wall.sgn_A]
    constructor <;> intro ha <;> est [ha, (e.coeff_pos h).1]
  · rw [ang_B, ang_B, Wall.sgn_B]
    constructor <;> intro ha <;> est [ha, (e.coeff_pos h).1]

lemma inbound_arm (h : arms.Small X m q B) (hb : 0 < D.sgn * B) :
    m.Inbound D (arms.arm X m q B) := by
  have hm := (e.valid h).pos
  refine ⟨e.interior h, (arm_side e h D).mpr hb, ?_⟩
  rw [← (e.interior h).reg_mul_w hm, e.w_eq h]
  est [hm.reg_pos (e.interior h), hb, (e.coeff_pos h).2]

lemma inbound_arm_flow (h : arms.Small X m q B) (hb : 0 < D.sgn * B) (ht : t ≤ 0) :
    m.Inbound D (m.flow (arms.arm X m q B) t) := by
  have hp := X.factor_pos (m.R_pos (arms.arm X m q B) t)
  rw [e.flow h ht]
  apply inbound_arm e (e.small_mul h ⟨hp, e.factor_le h ht⟩)
  rw [← mul_assoc]
  exact mul_pos hb (Real.rpow_pos_of_pos hp _)

lemma initial_arm (h : arms.Small .far m 0 B) (hb : 0 < D.sgn * B) :
    m.Initial D (arms.arm .far m 0 B) :=
  ⟨(e.valid h).running (e.q_eq h) (inbound_arm e h hb).side,
    e.flow_limit h, fun _ ht => inbound_arm_flow e h hb ht⟩

lemma FromMinus.exhaust (he : m.FromMinus z) (hz : m.Running z) :
    ∀ᶠ t in atBot, ∃ B, arms.Small .far m 0 B ∧ m.flow z t = arms.arm .far m 0 B :=
  (e.exhaust .far hz.toValid (fun _ => hz.zero) he).mono fun t h => by
    rw [(hz.flow t).zero] at h
    exact h

lemma FromMinus.initial (he : m.FromMinus z) (hz : m.Running z) :
    ∀ᶠ t in atBot, ∃ D, m.Initial D (m.flow z t) := by
  filter_upwards [he.exhaust e hz] with t ht
  obtain ⟨B, hb, h⟩ := ht
  rw [h]
  rcases lt_trichotomy B 0 with hl | rfl | hl
  · exact ⟨.B, initial_arm e hb (by rw [Wall.sgn_B]; est [hl])⟩
  · exfalso
    apply (hz.flow t).ne
    rw [h, e.arm_zero .far hz.pos]
    rfl
  · exact ⟨.A, initial_arm e hb (by rw [Wall.sgn_A]; est [hl])⟩

lemma FromMinus.arm (he : m.FromMinus z) (hz : m.Running z)
    (hs : ∀ᶠ t in atBot, m.angle D (m.flow z t) < m.theta D) :
    ∃ C : ℝ, 0 < D.sgn * C ∧ ∀ᶠ t in atBot,
      let B := C * (m.R z t) ^ (-m.p)
      arms.Small .far m 0 B ∧ m.flow z t = arms.arm .far m 0 B := by
  obtain ⟨a, ha, B, hb, he⟩ := (hs.and (he.exhaust e hz)).exists
  rw [he, arm_side e hb] at ha
  let z' := arms.arm .far m 0 B
  have rp (x : ℝ) := Real.rpow_pos_of_pos (m.R_pos z a) x
  refine ⟨B / (m.R z a)^(-m.p), by est [ha, rp (-m.p)], ?_⟩
  filter_upwards [eventually_le_atBot a] with s hs
  obtain ⟨t, rfl⟩ : ∃ t, s = a + t := ⟨s-a, by est⟩
  have ht : t ≤ 0 := by est [hs]
  have rp' := m.R_pos z' t
  dsimp only
  rw [hz.flow_add, hz.R_add, he, Real.mul_rpow (m.R_pos _ _).le rp'.le]
  rw [show B / (m.R z a)^(-m.p) * ((m.R z a)^(-m.p) * (m.R z' t)^(-m.p)) =
      B * ((m.R z' t)⁻¹)^m.p by
        rw [Real.inv_rpow rp'.le, ← Real.rpow_neg rp'.le]
        est [rp (-m.p)]]
  have hf := e.flow hb ht
  have hg := e.small_mul hb ⟨inv_pos.mpr rp', e.factor_le hb ht⟩
  simp only [zero_mul] at hf hg
  exact ⟨hg, hf⟩

private lemma Leg.near_angle (h : m.Leg D (-1) v) (hm : m.Pos) :
    ∀ᶠ x in 𝓝[<] (m.theta D), ∃ B, arms.Small .far m 0 B ∧
      m.angle D (arms.arm .far m 0 B) = x ∧ m.Reaches D (arms.arm .far m 0 B) v := by
  let z := m.launch D 0 v
  have hz := hm.running_launch D v
  obtain ⟨a, ha⟩ := eventually_atBot.mp
    ((eventually_lt_atBot 0).and (h.minus.1.exhaust e hz))
  let f (t : ℝ) := m.angle D (m.flow z t)
  have ht : Tendsto f atBot (𝓝 (m.theta D)) := by
    rw [← m.angle_euler D (-1)]
    exact ((m.continuous_angle D).tendsto _).comp h.minus.1
  have hfa : f a < m.theta D := (h.minus.2 a (ha a le_rfl).1).side
  filter_upwards [Ioo_mem_nhdsLT hfa] with x hx
  obtain ⟨b, hba, hb⟩ := ((eventually_le_atBot a).and
    (ht.eventually (lt_mem_nhds hx.2))).exists
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hba
    (hz.cont_angle D).continuousOn ⟨hx.1.le, le_of_lt hb⟩
  obtain ⟨ht0, B, hB, he'⟩ := ha t ht.2
  refine ⟨B, hB, ?_⟩
  rw [← he']
  exact ⟨he, hm.launch_reaches ht0 (fun s hs => h.minus.2 s hs.2)⟩

lemma Leg.unique_minus {v' : ℝ} (h : m.Leg D (-1) v) (hm : m.Pos)
    (h' : m.Leg D (-1) v') : v = v' := by
  obtain ⟨x, ⟨B, hb, he, hr⟩, B', hb', he', hr'⟩ :=
    ((h.near_angle e hm).and (h'.near_angle e hm)).exists
  have hx := m.ang_injective D (he.trans he'.symm)
  rcases lt_trichotomy B B' with h | rfl | h
  · exact absurd hx.symm (e.theta_lt hb hb' h).ne
  · exact hr.unique hr'
  · exact absurd hx (e.theta_lt hb' hb h).ne

end Arms

/-- Contact velocity on the inbound separatrix. -/
noncomputable abbrev tip (m : Wedge) (D : Wall) := m.inp D (-1)

variable (e : EjectionSpec)
include e

lemma Pos.leg_tip (hm : m.Pos) (D : Wall) :
    m.Leg D (-1) (m.tip D) := by
  obtain ⟨B, hb, hp⟩ := exists_signed_small e hm D .far
  obtain ⟨v, h, _⟩ := (initial_arm e hb hp).leg
  exact m.inp_spec ⟨v, h⟩

lemma Pos.leg (hm : m.Pos) (D : Wall) (hu : u ∈ Ico (-1) 1) :
    m.Leg D u (m.inp D u) := by
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    exact hm.leg_tip e D
  · exact hm.leg_finite D ⟨h, hu.2⟩

lemma Leg.unique (h : m.Leg D u v) (hm : m.Pos)
    {v' : ℝ} (h' : m.Leg D u v') : v = v' := by
  rcases h.mem.1.eq_or_lt with he | he
  · subst u
    exact h.unique_minus e hm h'
  · exact (h.reaches hm he).unique (h'.reaches hm he)

lemma Leg.inp (h : m.Leg D u v) (hm : m.Pos) :
    m.inp D u = v :=
  (m.inp_spec ⟨_, h⟩).unique e hm h

lemma Initial.reaches (h : m.Initial D z) : m.Reaches D z (m.tip D) := by
  obtain ⟨v, hv, hr⟩ := h.leg
  rwa [tip, hv.inp e h.running.toValid.pos]

lemma FromMinus.tip (he : m.FromMinus z) (hz : m.Running z) :
    ∃ D t, m.flow z t = m.launch D 0 (m.tip D) := by
  obtain ⟨s, D, h⟩ := (he.initial e hz).exists
  obtain ⟨t, _, h, _⟩ := h.reaches e
  exact ⟨D, s+t, (hz.flow_add _ _).trans h⟩

lemma FromMinus.tip_of_side (he : m.FromMinus z) (hz : m.Running z)
    (hs : ∀ᶠ t in atBot, m.angle D (m.flow z t) < m.theta D) :
    ∃ t, m.flow z t = m.launch D 0 (m.tip D) := by
  obtain ⟨s, hs, B, hb, he⟩ := (hs.and (he.exhaust e hz)).exists
  rw [he, arm_side e hb] at hs
  obtain ⟨t, _, h, _⟩ := (initial_arm e hb hs).reaches e
  exact ⟨s+t, by rw [hz.flow_add, he, h]⟩

/-! ## Sign of the contact velocity on the separatrix -/

omit e

lemma FromMinus.X' (he : m.FromMinus z) (hz : m.Valid z) (D : Wall) :
    Tendsto (m.X' D 1 z) atBot (𝓝 0) := by
  have hi := hz.pos.interior_euler (-1)
  have ha := hz.pos.valid_minus.analyticAt_x' zero_lt_one (hi.not_contact D.other)
  have ht := (fix_left (fix_left ha)).continuousAt.tendsto.comp he
  exact (ht.div_atTop (he.R hz)).congr fun t => (m.X'_unit D z t).symm

lemma FromMinus.X'_neg (he : m.FromMinus z) (hz : m.Valid z)
    (hc : ∀ s ≤ t, ¬ m.Contact D.other (m.flow z s)) :
    m.X' D 1 z t < 0 := by
  have ha : StrictAntiOn (m.X' D 1 z) (Iic t) :=
    hz.track.anti_X' ordConnected_Iic hc
  obtain ⟨s, hs⟩ := exists_lt t
  apply (ha hs.le (le_refl t) hs).trans_le
  exact ge_of_tendsto (he.X' hz D) ((eventually_lt_atBot s).mono fun _ h =>
    (ha (h.trans hs).le hs.le h).le)

lemma x'_launch (m : Wedge) (D : Wall) (q v ρ : ℝ) :
    m.x' D ρ (m.launch D q v) = m.bStar / ρ * v := by
  rw [x', v_launch, theta_launch, n_launch, ang_ang, cos_zero,
    mul_one, mul_zero, zero_div, sub_zero]

include e

lemma Pos.tip_neg (hm : m.Pos) (D : Wall) : m.tip D < 0 := by
  let z := m.launch D 0 (m.tip D)
  obtain ⟨he, hi⟩ := (hm.leg_tip e D).minus
  have hc : ∀ t ≤ 0, ¬ m.Contact D.other (m.flow z t) := by
    intro t ht
    rcases ht.lt_or_eq with h | rfl
    · exact (hi t h).interior.not_contact _
    · rw [flow_zero]
      exact (m.contact_launch D _ _).not_other hm
  have hx := he.X'_neg (hm.valid_launch D 0 _) hc
  rw [X'_zero, x'_launch] at hx
  est [hx, hm.bStar_pos]

lemma Pos.lt_tip (hm : m.Pos) (D : Wall) : -1 < m.tip D :=
  (hm.leg_tip e D).lt hm

lemma Pos.tip_lt (hm : m.Pos) (D : Wall) : m.tip D < -m.tip D := by
  est [hm.tip_neg e D]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
