module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PassagesSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.GateArc
import Mathlib.Analysis.Analytic.Uniqueness

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Filter Set Real
open scoped Topology

variable {m : Wedge} {z : State} {D : Wall} {q B s t : ℝ}

variable (e : EjectionSpec)
include e

/-! ## Direct shooting bracket -/

lemma arm_axis (h : arms.Small .near m q 0) (t : ℝ) :
    (m.flow (arms.arm .near m q 0) t).theta = m.theta .A := by
  let z := arms.arm .near m q 0
  let f := fun t => (m.flow z t).theta
  have he : f =ᶠ[𝓝 (-1)] fun _ => m.theta .A := by
    filter_upwards [gt_mem_nhds (show (-1:ℝ) < 0 by est)] with s hs
    have hs' := le_of_lt hs
    have hb := e.small_mul h ⟨ArmSide.factor_pos .near (m.R_pos z s), e.factor_le h hs'⟩
    rw [zero_mul] at hb
    change (m.flow z s).theta = m.theta .A
    rw [e.flow h hs', zero_mul, e.theta_eq hb, zero_mul, sub_zero]
  have ha : AnalyticOnNhd ℝ f univ := fun t _ =>
    (State.analyticAt_theta _).comp ((e.valid h).analyticAt_time_flow t)
  exact congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he) t

lemma arm_axis_interior (h : arms.Small .near m q 0) (t : ℝ) :
    m.Interior (m.flow (arms.arm .near m q 0) t) := by
  rw [Interior, arm_axis e h]
  exact (e.valid h).pos.theta_mem .A

lemma arm_axis_not_direct (h : arms.Small .near m q 0) (hq : q < 0) (D : Wall) :
    ¬ m.Direct D (arms.arm .near m q 0) 0 := by
  intro hd
  obtain ⟨t, ht⟩ := (tailSpec.negative_binary (e.valid h) hd.escape
    (by rwa [e.q_eq h, ArmSide.tag_near]) zero_lt_one).contacts.exists
  exact ht.not_interior (arm_axis_interior e h t)

lemma arm_zero_exit (h : arms.Small .near m 0 B) (hb : 0 < D.sgn * B) :
    m.Hyper D (arms.arm .near m 0 B) ∧ m.Direct D (arms.arm .near m 0 B) 0 := by
  let z := arms.arm .near m 0 B
  have hs := (inbound_arm e h hb).side
  have hz : m.Running z := (e.valid h).running (e.q_eq h) hs
  refine hz.zero_exit hz.zero ?_ hs
  have hl : Tendsto (fun t => (m.flow z t).v) atBot (𝓝 1) :=
    (State.continuous_v.tendsto _).comp (e.flow_limit h)
  rw [← m.flow_zero z]
  exact le_of_tendsto hl ((eventually_le_atBot 0).mono fun _ ht => hz.strict.monotone ht)

/-- At fixed small nonzero scaled departure amplitude, speed blows up
as the size shrinks at fixed energy. -/
lemma arm_large (h : arms.Small .near m 0 B) (hb : 0 < D.sgn * B) (k s : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      let z := arms.arm .near m (k * ρ^2) B
      arms.Small .near m (k * ρ^2) B ∧ m.Direct D z 0 ∧ m.Hyper D z ∧
      s < m.speed D ρ z := by
  let z := arms.arm .near m 0 B
  have hz : m.Valid z := e.valid h
  have hi : m.Interior (m.flow z 0) := by rw [flow_zero]; exact e.interior h
  obtain ⟨hh, hd⟩ := arm_zero_exit e h hb
  obtain ⟨b, hbp, hb⟩ := exists_between hh.pos
  have ht : Tendsto (fun ρ => (m, k * ρ^2, B)) (𝓝 (0 : ℝ)) (𝓝 (m, (0 : ℝ), B)) := by
    have hc := (continuous_const (y := m)).prodMk (((continuous_id.pow 2).const_mul k).prodMk
      (continuous_const (y := B)))
    simpa using hc.tendsto (0 : ℝ)
  have hu : Tendsto (fun ρ => arms.arm .near m (k * ρ^2) B) (𝓝 (0 : ℝ)) (𝓝 z) :=
    (e.analytic h).continuousAt.tendsto.comp ht
  have hs : ∀ᶠ ρ in 𝓝 (0 : ℝ), s * ρ < b :=
    (continuous_id.const_mul s).continuousAt.eventually_lt continuousAt_const
      (by simpa using hbp)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [ht.eventually (e.eventually_small h),
    hu.eventually (hz.near_hyper hh hb),
    hu.eventually (hz.open_direct hh hd.clear (hi.not_contact _)), hs]
    with ρ hρ hh hd hs hp
  obtain ⟨hh, hb⟩ := hh (e.valid hρ)
  refine ⟨hρ, hd (e.valid hρ), hh, ?_⟩
  rw [speed_eq]
  exact (lt_div_iff₀ hp).mpr (hs.trans hb)

theorem Pos.arms_reach (hm : m.Pos) (D : Wall) {k : ℝ} (hk : k < 0)
    (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioo 0 ε, ∃ P : ℝ, 0 < P ∧
      let B := fun a : ℝ => (D.sgn * a) * ρ ^ (m.p - 1)
      let z := fun a => arms.arm .near m (k * ρ^2) (B a)
      (∀ a ∈ Icc 0 P, arms.Small .near m (k * ρ^2) (B a)) ∧
      ¬ m.Direct D (z 0) 0 ∧
      m.Direct D (z P) 0 ∧ m.Hyper D (z P) ∧ s < m.speed D ρ (z P) := by
  obtain ⟨b, h, hb⟩ := exists_signed_small e hm D .near
  obtain ⟨ρ, hρ, h, he⟩ := ((show ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 ε from
    Ioo_mem_nhdsGT hε).and (arm_large e h hb k s)).exists
  have hp := Real.rpow_pos_of_pos hρ.1 (m.p - 1)
  let P := D.sgn * b / ρ ^ (m.p - 1)
  have hP : 0 < P := div_pos hb hp
  refine ⟨ρ, hρ, P, hP, ?_⟩
  intro B z
  have hbP : B P = b := by dsimp [B, P]; est [hp, D.sgn_sq]
  have hs (a) (ha : a ∈ Icc 0 P) : arms.Small .near m (k * ρ^2) (B a) := by
    rw [← hbP] at h
    refine e.mono h le_rfl ?_
    dsimp [B]
    rw [abs_mul, abs_mul, abs_mul _ (ρ ^ _), abs_mul _ P,
      abs_of_nonneg ha.1, abs_of_pos hP]
    est [ha.2]
  refine ⟨hs, ?_, ?_⟩
  · have hs0 := hs 0 ⟨le_rfl, hP.le⟩
    dsimp only [z, B] at hs0 ⊢
    rw [mul_zero, zero_mul] at hs0 ⊢
    exact arm_axis_not_direct e hs0 (by est [hk, hρ.1]) D
  · dsimp only [z]
    rw [hbP]
    exact he

/-! ## Ejection with a first contact -/

lemma Valid.inbound_ejection (hz : m.Valid z) (he : Tendsto (m.flow z) atBot (𝓝 (m.euler 1)))
    (hd : m.Contact D z) (hi : ∀ t < 0, m.Interior (m.flow z t)) (ht : t < 0) :
    m.Inbound D (m.flow z t) := by
  obtain ⟨s, hs, B, hb, hs'⟩ := ((eventually_lt_atBot t).and
    (e.exhaust .near hz (by simp) he)).exists
  obtain ⟨F, h⟩ : ∃ F, m.Inbound F (m.flow z s) := by
    rcases lt_trichotomy 0 B with h | rfl | h
    · rw [hs']
      exact ⟨.A, inbound_arm e hb (by simpa using h)⟩
    · have hi' := arm_axis_interior e hb (-s)
      rw [← hs', hz.flow_neg] at hi'
      exact absurd hi' hd.not_interior
    · rw [hs']
      exact ⟨.B, inbound_arm e hb (by simpa using h)⟩
  obtain ⟨r, hr, hc, hi'⟩ := (hz.flow s).inbound_first h.side.le h.heading
    (neg_pos.mpr (hs.trans ht)) (by rw [hz.flow_neg]; exact fun h => hd.not_interior h.interior)
  have he : r = -s := hr.2.eq_or_lt.resolve_right fun h => by
    rw [← hz.flow_add] at hc
    exact hc.not_interior (hi _ (by est [h]))
  subst r
  rw [hz.flow_neg] at hc
  rcases Auxiliary.wall_cases D F with rfl | rfl
  · rw [hz.flow_sub s]
    exact hi' _ ⟨sub_pos.mpr hs, by est [ht]⟩
  · exact absurd hc (hd.not_other hz.pos)

omit e

namespace Track

variable (a : Track m)

lemma ejection_positive (he : Tendsto a.Z atBot (𝓝 (m.euler 1))) (D : Wall) :
    ∀ᶠ t in atBot, 0 < a.X' D t ∧ 0 < a.Y' D t := by
  have hi := a.pos.interior_euler 1
  have hw := (fix_left (a.pos.analyticAt_w hi)).continuousAt.tendsto.comp he
  have hφ : Tendsto (a.φ D) atBot (𝓝 (m.theta D)) := by
    rw [← m.angle_euler D 1]
    exact ((m.continuous_angle D).tendsto _).comp he
  have hc := (continuous_cos.tendsto _).comp hφ
  have hs := (continuous_sin.tendsto _).comp hφ
  have hv := (State.continuous_v.tendsto _).comp he
  rw [v_euler] at hv
  rw [w_euler] at hw
  have hx := (hv.mul hc).sub ((hw.const_mul D.sgn).mul hs)
  have hy := (hv.mul hs).add ((hw.const_mul D.sgn).mul hc)
  rw [one_mul, mul_zero, zero_mul, sub_zero] at hx
  rw [one_mul, mul_zero, zero_mul, add_zero] at hy
  filter_upwards [hx.eventually (lt_mem_nhds (a.pos.cos_theta_pos D)),
    hy.eventually (lt_mem_nhds (a.pos.sin_theta_pos D))] with t hx hy
  have hp := div_pos a.pos.bStar_pos (a.R_pos t)
  change 0 < m.x' D (a.R t) (a.Z t) ∧ _
  rw [(a.valid t).x'_polar]
  exact ⟨mul_pos hp hx, mul_pos hp hy⟩

lemma Estar_inbound (hi : m.Inbound D (a.Z t)) (hy : 0 < a.Y' D t) :
    cos (m.theta D) ^ 2 * a.h < a.E D (m.Hstar D) t := by
  have hj : a.J D t < 0 :=
    mul_neg_of_pos_of_neg (div_pos a.pos.bStar_pos (a.R_pos t)) (hi.heading_w a.pos)
  rw [a.J_eq] at hj
  have hc : cos (m.theta D) ≤ cos (a.φ D t) := (a.valid t).cos_lower hi.side.le
  have hp := a.pos.cos_theta_pos D
  have hsq : (a.Y' D t * cos (a.φ D t)) ^ 2 < (a.X' D t * sin (a.φ D t)) ^ 2 := by
    est [hj, hy, hc, hp]
  have hx : cos (a.φ D t) ^ 2 * (a.X' D t ^ 2 + a.Y' D t ^ 2) < a.X' D t ^ 2 := by
    est [hsq, sin_sq_add_cos_sq (a.φ D t)]
  have hx' : cos (m.theta D) ^ 2 * ((a.X' D t ^ 2 + a.Y' D t ^ 2) / 2) <
      a.X' D t ^ 2 / 2 := by
    est [hc, hp, hx]
  rw [a.kinetic D hi.interior] at hx'
  rw [E]
  est [hx', a.Hstar_le hi.side.le hi.interior]

/-- At an Euler crossing out of the D side, the ejection energy
inequality forces a previous turnaround of the outer coordinate.
From there we integrate against the wall force bound. -/
lemma turn_bound (hst : s ≤ t) (hs : ∀ x ∈ Icc s t, a.φ D x ≤ m.theta D)
    (hx : 0 < a.X' D s)
    (hE : cos (m.theta D) ^ 2 * a.h < a.E D (m.Hstar D) s)
    (he : a.φ D t = m.theta D) (hd : 0 ≤ a.φ' D t) :
    a.X' D t < 0 ∧ m.d D ^ 2 * a.h < a.E D (m.H D 0) t := by
  have hc (x) (h : x ∈ Icc s t) := a.clear_of_side (hs x h)
  have ha := a.anti_X' ordConnected_Icc hc
  have hE' (x) (hx : x ∈ Icc s t) (hv : 0 ≤ a.X' D x) :
      cos (m.theta D) ^ 2 * a.h < a.E D (m.Hstar D) x := by
    have hsub := Icc_subset_Icc_right (b := s) hx.2
    exact hE.trans_le (a.mono_Estar ordConnected_Icc (fun y hy => hs y (hsub hy))
      (fun _ hy => hv.trans (ha.antitoneOn (hsub hy) hx hy.2))
      ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1)
  have ht : a.X' D t < 0 :=
    lt_of_not_ge fun h => (hE' t ⟨hst, le_rfl⟩ h).not_ge (a.Estar_euler he hd h)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hst
    (fun x h => (a.dX' (hc x h)).continuousAt.continuousWithinAt) ⟨ht.le, hx.le⟩
  have hl := hE' r hr hr0.ge
  rw [E, hr0, a.pos.Hstar_eq] at hl
  have hp := a.pos.cos_theta_pos D
  have hl' : a.h < -(m.star * cos (m.theta D) / a.X D r) := by est [hl, hp]
  have hv : m.d D ^ 2 * a.h < a.E D (m.H D 0) r := by
    rw [E, hr0, ← (eq_div_iff (mul_pos a.pos.star_pos hp).ne').mp (a.pos.d_sq D)]
    est [hl', a.pos.d_pos D]
  have hsub := Icc_subset_Icc_left (b := t) hr.1
  exact ⟨ht, hv.trans_le (a.mono_E0 ordConnected_Icc (fun x hx => hc x (hsub hx))
    (fun _ hx => (ha.antitoneOn hr (hsub hx) hx.1).trans_eq hr0)
    ⟨le_rfl, hr.2⟩ ⟨hr.2, le_rfl⟩ hr.2)⟩

lemma E0_euler (he : a.φ D t = m.theta D) :
    a.E D (m.H D 0) t = a.X' D t ^ 2 / 2 - m.d D ^ 2 * a.U t := by
  rw [E, a.U_euler he, a.X_eq, he, a.pos.d_sq]
  est [a.pos.cos_theta_pos D, a.pos.star_pos]

lemma incompatible_projections
    (he : a.φ D t = m.theta D)
    (h1 : a.X' D t < 0) (h2 : 0 < a.X' D.other t)
    (hd : m.d D ^ 2 * a.h < a.E D (m.H D 0) t)
    (hf : m.d D.other ^ 2 * a.h < a.E D.other (m.H D.other 0) t) :
    False := by
  let S := √(a.X' D t ^ 2 + a.Y' D t ^ 2)
  have hi := (m.interior_iff_angle D).mpr (he.symm ▸ a.pos.theta_mem D)
  have hp : 0 < S := by dsimp [S]; est [h1]
  have hk : S^2 / 2 = a.h + a.U t := by
    dsimp [S]; rw [Real.sq_sqrt (by est), a.kinetic D hi]
  have he' : a.φ D.other t = m.theta D.other := by
    rw [φ, ang_other, theta_other]
    exact congrArg (m.alpha - ·) he
  rw [a.E0_euler he] at hd
  rw [a.E0_euler he'] at hf
  have hd' : a.X' D t < -(m.d D * S) := by
    est [hd, h1, hk, hp, a.pos.d_pos D]
  have hf' : m.d D.other * S < a.X' D.other t := by
    est [hf, h2, hk, hp, a.pos.d_pos D.other]
  have hx : a.X' D t < -(sin (m.theta D.other) * S) := by
    est [hd', hp, a.pos.sin_lt_d D]
  have hs : S^2 = a.X' D t ^ 2 + a.Y' D t ^ 2 := Real.sq_sqrt (by est)
  have hy : a.Y' D t ≤ cos (m.theta D.other) * S := by
    est [hx, hs, hp, a.pos.sin_theta_pos D.other, a.pos.cos_theta_pos D.other,
      sin_sq_add_cos_sq (m.theta D.other)]
  have hr : a.X' D.other t < sin (m.theta D) * S := by
    rw [a.X'_other, show m.theta D = m.alpha - m.theta D.other by
      rw [theta_other, sub_sub_cancel], sin_sub]
    est [hx, hy, a.pos.cos_pos ⟨a.pos.alpha_pos.le, le_rfl⟩, a.pos.sin_alpha_pos]
  have hb := a.pos.sin_lt_d D.other
  rw [Wall.other_other] at hb
  est [hb, hp, hr, hf']

lemma cross_after (hf : m.Escape D.other a.z) (hb : 2 * a.h < a.speed D.other ^ 2)
    (hs : a.φ D 0 < m.theta D) :
    ∃ t > 0, a.φ D t = m.theta D ∧ 0 ≤ a.φ' D t ∧
      ∀ x ∈ Icc 0 t, a.φ D x ≤ m.theta D := by
  obtain ⟨t, ht, hf⟩ := ((eventually_ge_atTop 0).and (a.binary_sector hf hb)).exists
  have hn := (a.φ_other_le D t).mp hf.le
  obtain ⟨x, hx, he, hv, h⟩ := a.first_euler ht hs hn
  refine ⟨x, hx.1, he, hv, fun y hy => ?_⟩
  rcases hy.2.eq_or_lt with rfl | h'
  · exact he.le
  · exact (h y ⟨hy.1, h'⟩).le

include e

theorem degree_exclusion (he : Tendsto a.Z atBot (𝓝 (m.euler 1)))
    (hd : m.Contact D a.z) (hi : ∀ t < 0, m.Interior (a.Z t))
    (hf : m.Direct D.other a.z 0)
    (hh : a.h ≤ 0) (hb : 2 * a.h < a.speed D.other ^ 2) : False := by
  have h0 : a.φ D 0 < m.theta D := by
    rw [φ, Z, flow_zero]
    exact lt_of_eq_of_lt hd (a.pos.theta_pos D)
  obtain ⟨t, ht, hθ, hv, hs⟩ := a.cross_after hf.escape hb h0
  have hin (x) (hx : x < 0) : m.Inbound D (a.Z x) :=
    a.hz.inbound_ejection e he hd hi hx
  obtain ⟨s, hs0, hx, hy⟩ := ((eventually_lt_atBot 0).and (a.ejection_positive he D)).exists
  have hside (x) (h : x ∈ Icc s t) : a.φ D x ≤ m.theta D := by
    rcases lt_or_ge x 0 with hl | hg
    · exact (hin x hl).side.le
    · exact hs x ⟨hg, h.2⟩
  obtain ⟨hv', hl⟩ := a.turn_bound (hs0.trans ht).le hside hx
    (a.Estar_inbound (hin s hs0) hy) hθ hv
  apply a.incompatible_projections hθ hv' (a.X'_pos hf ht) hl
  refine lt_of_lt_of_le ?_ (a.E0_lower hf ht)
  est [a.pos.d_pos D.other, hh, hb]

end Track
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
end

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Set Filter Real Auxiliary
open scoped Topology

variable {m : Wedge} {D M : Wall} {z : State} {s t q v : ℝ}

/-! ## Contact-free tails at negative energy -/

namespace Track
variable (a : Track m)

lemma lt_speed_sq (hh : a.h < 0) (D : Wall) : 2 * a.h < a.speed D ^ 2 := by est [hh]

lemma no_contact_inward (hh : a.h < 0)
    (hi : ∀ᶠ t in atTop, m.Interior (a.Z t)) :
    Capped a.τ ∧ ∀ᶠ t in atTop, (a.Z t).v ≤ 0 := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp hi
  have hc (F : Wall) : m.Clear F a.z t :=
    fun s hs => (ht s hs.le).not_contact _
  have hn (F : Wall) : ¬ m.Direct F a.z t := by
    intro hd
    exact (a.binary_contacts hd.escape (a.lt_speed_sq hh F)) (hi.mono fun _ h => h.not_contact F)
  constructor
  · by_contra h
    exact hn .A (a.direct_of_time (hc _) (a.τ_rising.top h))
  have neg (F : Wall) : ∀ᶠ t in atTop, a.X' F t < 0 := by
    by_contra! h
    exact hn F (tailSpec.direct_of_frequent a.hz (hc F) a.hρ h)
  let D := Wall.A
  filter_upwards [hi, neg D, neg D.other] with t hi h g
  have hp (F : Wall) : 0 < sin (a.φ F t) := (a.valid t).sin_pos (hi.not_contact F)
  have : a.P t < 0 := by
    est [a.P_sin D t, a.pos.sin_alpha_pos, h, g, hp D, hp D.other]
  rw [a.v_eq]
  est [this, a.R_pos t, a.pos.bStar_pos]

lemma radius_collapse (ht : Capped a.τ) (hv : ∀ᶠ t in atTop, (a.Z t).v ≤ 0) :
    Tendsto a.R atTop (𝓝 0) := by
  have hf : Falling a.R := fall (hv.mono fun t h =>
    ⟨_, a.dR t, by est [(a.valid t).rate_nonneg, a.R_pos t, h]⟩)
  have hr := Eventually.of_forall (f := atTop) (fun t => (a.R_pos t).le)
  obtain ⟨r, hr'⟩ := hf.limit ⟨0, hr⟩
  rcases (ge_of_tendsto hr' hr).eq_or_lt with e|hp
  · rwa [e]
  obtain ⟨b, hb, hbr⟩ := exists_between hp
  obtain ⟨B, hB⟩ := a.v_bounded hv (a.q_capped hf.capped)
  exact False.elim ((a.leaves ht hf.capped ⟨b, hb, hr'.eventually (le_mem_nhds hbr)⟩ B).frequently
    (hB.mono fun _ h => not_lt.mpr h))

lemma toEuler_of_collapse (hr : Tendsto a.R atTop (𝓝 0))
    (hv : ∀ᶠ t in atTop, (a.Z t).v ≤ 0) :
    m.ToEuler a.z (-1) := by
  have hq : Tendsto (fun t => (a.Z t).q) atTop (𝓝 0) := by
    simp only [a.q_eq]
    simpa using (hr.pow 2).const_mul a.h
  have hg : Tendsto (fun t => (a.Z t).q / m.star) atTop (𝓝 0) := by
    simpa using hq.div_const m.star
  obtain ⟨b, hb⟩ := (a.lyap_falling hv).limit ⟨-1, by
    filter_upwards [hg.eventually (ge_mem_nhds zero_lt_one)] with t h
    unfold lyap
    est [h]⟩
  have hs : Tendsto (fun t => (a.Z t).v ^ 2) atTop (𝓝 b) := by
    simpa [lyap] using hb.add hg
  have hl : Tendsto (fun t => (a.Z t).v) atTop (𝓝 (-√b)) :=
    hs.sqrt.neg.congr' (hv.mono fun _ h => by rw [sqrt_sq_eq_abs, abs_of_nonpos h, neg_neg])
  obtain ⟨he, hb⟩ := a.hz.tendsto_euler hq hl
  rwa [← show -√b = -1 by est [hb, sqrt_nonneg b]]

lemma toEuler_of_no_contact (hh : a.h < 0)
    (hi : ∀ᶠ t in atTop, m.Interior (a.Z t)) :
    m.ToEuler a.z (-1) := by
  obtain ⟨ht, hv⟩ := a.no_contact_inward hh hi
  exact a.toEuler_of_collapse (a.radius_collapse ht hv) hv

end Track

/-! ## Predecessor contact -/

lemma Valid.track_h (hz : m.Valid z) : hz.track.h = z.q := by
  simp [track, Track.h]

lemma Contact.side (hd : m.Contact D z) (hm : m.Pos) :
    m.ang D z.theta < m.theta D := by
  rw [show m.ang D z.theta = 0 from hd]
  exact hm.theta_pos D

variable (e : EjectionSpec)

include e in
lemma FromMinus.first_contact (he : m.FromMinus z) (hz : m.Running z)
    (hd : m.Contact D z) (hi : ∀ t < 0, m.Interior (m.flow z t)) :
    z = m.launch D 0 (m.tip D) := by
  obtain ⟨F, t, ht⟩ := he.tip e hz
  have hf : m.Contact F (m.flow z t) := ht.symm ▸ m.contact_launch ..
  rcases lt_trichotomy t 0 with h|h|h
  · exact absurd (hi t h) hf.not_interior
  · rw [h, flow_zero] at hf ht
    rcases wall_cases D F with rfl|rfl
    · exact ht
    · exact absurd hf (hd.not_other hz.pos)
  · have g := ((hz.pos.leg_tip e F).minus.2 (-t) (neg_lt_zero.mpr h)).interior
    rw [← ht, hz.toValid.flow_neg] at g
    exact absurd g hd.not_interior

include e in
theorem Valid.predecessor (hz : m.Valid z) (hq : z.q ≤ 0)
    (hd : m.Contact D.other z) (hf : m.Direct D z 0) :
    ∃ t < 0, ¬ m.Interior (m.flow z t) := by
  by_contra! hi
  have hr : ∀ᶠ t in atTop, m.Interior (m.flow z.rev t) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hz.flow_rev, interior_rev]
    exact hi _ (neg_lt_zero.mpr ht)
  rcases hq.lt_or_eq with hn|h0
  · have he : m.ToEuler z.rev (-1) :=
      hz.rev.track.toEuler_of_no_contact (by rwa [hz.rev.track_h]) hr
    unfold ToEuler at he
    have g := (State.continuous_rev.tendsto _).comp (he.comp tendsto_neg_atBot_atTop)
    rw [rev_euler, neg_neg] at g
    have g' : Tendsto (m.flow z) atBot (𝓝 (m.euler 1)) :=
      g.congr fun t => by simp [hz.flow_rev]
    have h : hz.track.h < 0 := by rwa [hz.track_h]
    exact hz.track.degree_exclusion e g' hd hi (by rwa [Wall.other_other]) h.le
      (hz.track.lt_speed_sq h _)
  · have hs := hd.side hz.pos
    have hw := hz.running h0 hs
    obtain ⟨L, he⟩ := hz.rev.euler_of_no_contact h0 hr
    rcases sq_eq_one_iff.mp (he.sq hz.rev) with rfl|rfl
    · have he' := he.rev hz.rev
      rw [State.rev_rev] at he'
      rw [he'.first_contact e hw hd hi] at hf
      exact hz.pos.not_direct_other_tip e D hf
    · have hv : 1 < z.v := neg_lt_neg_iff.mp (he.start_lt hw.rev)
      exact tailSpec.not_hyper_other hz hf.escape (hz.zero_exit h0 hv.le hs).1

/-! ## Bounds at the mark -/

lemma Valid.mark_bound (hz : m.Valid z) (hq : z.q ≤ 0)
    (hd : m.Contact D.other z) (hf : m.Direct D z 0) :
    |z.q| ≤ m.star / cos m.alpha := by
  have hc := hz.pos.cos_pos (right_mem_Icc.mpr hz.pos.alpha_pos.le)
  rw [abs_of_nonpos hq]
  rcases hq.eq_or_lt with h|h
  · est [hc, hz.pos.star_pos, h]
  let a := hz.track
  rw [← hz.track_h] at h ⊢
  change -a.h ≤ _
  have hs : a.φ D.other 0 < m.theta D.other := by
    rw [Track.φ, Track.Z, flow_zero]
    exact hd.side hz.pos
  obtain ⟨t, ht, he, _⟩ := a.cross_after
    (by rw [Wall.other_other]; exact hf.escape) (a.lt_speed_sq h _) hs
  have hr : cos m.alpha ≤ a.R t ^ 2 := calc
    _ ≤ a.X D 0 := by
      have h := a.le_X D 0
      rwa [show a.R 0 = 1 by simp [Track.R, a, track], one_pow, one_mul] at h
    _ ≤ a.X D t := (a.mono hf self_mem_Ici ht.le ht).le
    _ ≤ _ := a.X_le D t
  have hk := a.kinetic D (a.interior_euler he)
  rw [a.U_euler he] at hk
  have : -a.h ≤ m.star / a.R t ^ 2 := by est [hk]
  est [this, hr, hc, hz.pos.star_pos]

@[expose] def marks (m : Wedge) (D : Wall) (B : ℝ) : Set State :=
  {z | (m.Valid z ∧ m.Direct D z 0) ∧ m.Contact D.other z ∧ z.q ≤ 0 ∧ |z.v| ≤ B}

lemma Pos.compact_marks (hm : m.Pos) (D : Wall) (B : ℝ) :
    IsCompact (m.marks D B) := by
  have hc : IsClosed {z | m.Valid z ∧ m.Direct D z 0} :=
    (m.isClosed_direct D).preimage (continuous_id.prodMk continuous_const)
  refine (hm.compact_valid (m.star / cos m.alpha) B).of_isClosed_subset
    (hc.inter ((m.isClosed_contact _).inter
      ((isClosed_le State.continuous_q continuous_const).inter
       (isClosed_le State.continuous_v.abs continuous_const)))) ?_
  rintro z ⟨⟨hz, hf⟩, hd, hq, hb⟩
  exact ⟨hz, hz.mark_bound hq hd hf, hb⟩

lemma Pos.bounds_marks (hm : m.Pos) (D : Wall) :
    ∃ B, ∀ z : State, m.Valid z → z.q ≤ 0 → m.Contact D.other z →
      m.Direct D z 0 → m.Escape D z.rev → z ∈ m.marks D B := by
  obtain ⟨B, hb⟩ := hm.large_test D.other
  have le {z} (hz : m.Valid z) (hq : z.q ≤ 0)
      (hd : m.Contact D.other z) (he : m.Escape D z) : z.v ≤ B :=
    le_of_not_gt fun h => tailSpec.not_hyper_other hz he (hb z hz hq (hd.side hm) h).hyper
  refine ⟨B, fun z hz hq hd hf he => ⟨⟨hz, hf⟩, hd, hq, abs_le.mpr ⟨?_, le hz hq hd hf.escape⟩⟩⟩
  exact neg_le.mp (show -z.v ≤ B from le hz.rev hq hd he)

/-! ## Isolation and persistence of contacts -/

lemma Valid.separated (hz : m.Valid z) (ht : ¬ m.Interior (m.flow z t))
    {I : Set ℝ} (hI : I ∈ 𝓝 t) :
    ∃ a b : ℝ, a < t ∧ t < b ∧ Icc a b ⊆ I ∧ ∀ᶠ y in 𝓝 z, m.Valid y →
      ∀ s ∈ Icc a b, ¬ m.Interior (m.flow y s) →
        ∀ x ∈ Icc a b, x ≠ s → m.Interior (m.flow y x) := by
  obtain ⟨D, hd⟩ := (hz.flow t).interior_or_contact.resolve_left ht
  obtain ⟨τ, _, _, J, hJ, hj⟩ := hz.contact_time hd
  obtain ⟨l, u, h, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hI hJ)
  obtain ⟨a, hl, ha⟩ := exists_between h.1
  obtain ⟨b, hb, hu⟩ := exists_between h.2
  have sub' := (Icc_subset_Ioo hl hu).trans sub
  refine ⟨a, b, ha, hb, sub'.trans inter_subset_left, ?_⟩
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hj] with y hy
  intro hv s hs hn x hx hne
  have hτ := (hy hv).2.2
  obtain rfl : s = τ (m, y) := by_contra fun h => hn (hτ s (sub' hs).2 h)
  exact hτ x (sub' hx).2 hne

lemma Valid.persist_after (hz : m.Valid z) (hs : ¬ m.Interior (m.flow z s)) (ht : s < t)
    {U : Set State} (hop : IsOpen U) (hu : {w | m.Interior w} ⊆ U)
    (hg : ∀ x ∈ Ioc s t, m.flow z x ∈ U) :
    ∃ I ∈ 𝓝 s, ∀ᶠ y in 𝓝 z, m.Valid y →
      ∀ r ∈ I, ¬ m.Interior (m.flow y r) → r < t ∧ ∀ x ∈ Ioc r t, m.flow y x ∈ U := by
  obtain ⟨a, b, ha, hb, sub, h⟩ := hz.separated hs (Iio_mem_nhds ht)
  have g : ∀ᶠ y in 𝓝 z, ∀ x ∈ Icc b t, m.flow y x ∈ U :=
    tube isCompact_Icc fun x hx =>
      (hz.tendsto_flow tendsto_const_nhds (continuous_fst.tendsto (z,x))
        (continuous_snd.tendsto _)).eventually
        (hop.eventually_mem (hg x ⟨hb.trans_le hx.1, hx.2⟩))
  refine ⟨_, Icc_mem_nhds ha hb, ?_⟩
  filter_upwards [h, g] with y h g
  intro hv r hr hn
  refine ⟨sub hr, fun x hx => ?_⟩
  rcases le_total b x with he|he
  · exact g x ⟨he, hx.2⟩
  · exact hu (h hv r hr hn x ⟨hr.1.trans hx.1.le, he⟩ hx.1.ne')

/-- First future contact. -/
structure Hit (m : Wedge) (z : State) (t : ℝ) : Prop where
  pos : 0 < t
  not_interior : ¬ m.Interior (m.flow z t)
  gap (s : ℝ) (hs : s ∈ Ioo 0 t) : m.Interior (m.flow z s)

lemma Hit.unique (hs : m.Hit z s) (ht : m.Hit z t) : s = t :=
  le_antisymm (le_of_not_gt fun h => ht.not_interior (hs.gap t ⟨ht.pos, h⟩))
    (le_of_not_gt fun h => hs.not_interior (ht.gap s ⟨hs.pos, h⟩))

lemma Valid.exists_hit (hz : m.Valid z) (ht : 0 < t) (hn : ¬ m.Interior (m.flow z t)) :
    ∃ s, m.Hit z s := by
  obtain ⟨u, hu, hi⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (nhdsGT_le_nhdsNE 0 (hz.eventually_interior 0))
  have h : u < t := lt_of_not_ge fun h => hn (hi ⟨ht, h⟩)
  have hop : IsOpen {x | m.Interior (m.flow z x)} :=
    m.isOpen_interior.preimage hz.continuous_flow
  obtain ⟨s, hs, hn, hg⟩ := first_fail hop h.le (hi ⟨hu, le_rfl⟩) hn
  refine ⟨s, lt_trans hu hs.1, hn, fun x hx => ?_⟩
  rcases le_total x u with h|h
  · exact hi ⟨hx.1, h⟩
  · exact hg x ⟨h, hx.2⟩

lemma Hit.persist (ht : m.Hit z t) (hz : m.Valid z) (hn : ¬ m.Interior z)
    (hd : m.Contact D (m.flow z t)) {I : Set ℝ} (hI : I ∈ 𝓝 t) :
    ∀ᶠ y in 𝓝 z, m.Valid y → ¬ m.Interior y →
      ∃ s ∈ I, m.Hit y s ∧ m.Contact D (m.flow y s) := by
  obtain ⟨a, b, ha, hb, sub, sep⟩ :=
    hz.separated ht.not_interior (inter_mem hI (Ioi_mem_nhds ht.pos))
  have h : 0 < a := (sub (left_mem_Icc.mpr (ha.trans hb).le)).2
  obtain ⟨J, hJ, start⟩ := hz.persist_after (by rwa [flow_zero]) h m.isOpen_interior
    subset_rfl (fun x hx => ht.gap x ⟨hx.1, hx.2.trans_lt ha⟩)
  filter_upwards [start, sep, hz.persist_contact hd (Icc_mem_nhds ha hb)] with y start sep hit
  intro hy hn
  obtain ⟨s, hs, hd⟩ := hit hy
  refine ⟨s, (sub hs).1, ⟨(sub hs).2, hd.not_interior, fun x hx => ?_⟩, hd⟩
  rcases le_total x a with h|h
  · exact (start hy 0 (mem_of_mem_nhds hJ) (by rwa [flow_zero])).2 x ⟨hx.1, h⟩
  · exact sep hy s hs hd.not_interior x ⟨h, hx.2.le.trans hs.2⟩ hx.2.ne

/-! ## Persistence of marks and local test -/

private lemma tendsto_launch (m : Wedge) (M : Wall) (q v : ℝ) :
    Tendsto (fun p : ℝ × ℝ => m.launch M p.1 p.2) (𝓝 (q, v)) (𝓝 (m.launch M q v)) :=
  (continuous_fst.prodMk (continuous_const.prodMk
    (continuous_snd.prodMk continuous_const))).tendsto (q, v)

lemma Pos.mark_persists (hm : m.Pos) (ht : m.Mark D M (m.launch M q v) t)
    {I : Set ℝ} (hI : I ∈ 𝓝 t) :
    ∀ᶠ p in 𝓝 (q, v), ∃ s ∈ I, m.Mark D M (m.launch M p.1 p.2) s := by
  rcases wall_cases D M with h|h <;> subst M
  · have hit : m.Hit (m.launch D q v) t := ⟨ht.pos, ht.contact.not_interior, ht.gap⟩
    have hp := hit.persist (hm.valid_launch ..) (m.contact_launch ..).not_interior ht.contact hI
    filter_upwards [(m.tendsto_launch D q v).eventually hp] with p h
    obtain ⟨s, hs, g, hd⟩ := h (hm.valid_launch ..) (m.contact_launch ..).not_interior
    exact ⟨s, hs, g.pos.le, iff_of_false g.pos.ne' (not_not.mpr rfl), hd, g.gap⟩
  · rw [ht.unique (m.mark_zero ..)] at hI
    exact Eventually.of_forall fun p => ⟨0, mem_of_mem_nhds hI, m.mark_zero ..⟩

lemma Pos.local_test (hm : m.Pos) (ht : m.Mark D M (m.launch M q v) t)
    (hd : m.Direct D (m.launch M q v) t) (hs : t < s) :
    ∀ᶠ p in 𝓝 (q, v), (m.HalfGate D M p.1 p.2 ↔ m.Direct D (m.launch M p.1 p.2) s) := by
  obtain ⟨I, hI, g⟩ := (hm.valid_launch ..).persist_after ht.contact.not_interior hs
    (m.isClosed_contact D.other).isOpen_compl
    (fun _ h => Interior.not_contact h _)
    (fun x h => hd.clear x h.1)
  filter_upwards [hm.mark_persists ht hI, (m.tendsto_launch M q v).eventually g]
    with p hp h
  obtain ⟨r, hr, ht⟩ := hp
  have hv := hm.valid_launch M p.1 p.2
  obtain ⟨hs, hc⟩ := h hv r hr ht.contact.not_interior
  exact ht.half_iff.trans (hv.direct_before hs.le hc)

/-! ## Compactness via tracing back from the mark -/

/-- The step from the mark back toward the middle; `t` is the elapsed
flow time, not signed. We do not yet require ending at `M`. -/
structure StepBack (m : Wedge) (D M : Wall) (z : State) (t : ℝ) : Prop where
  same : M = D → m.Hit z.rev t
  different : M ≠ D → t = 0

lemma StepBack.unique (hs : m.StepBack D M z s) (ht : m.StepBack D M z t) : s = t := by
  by_cases h : M = D
  · exact (hs.same h).unique (ht.same h)
  · rw [hs.different h, ht.different h]

lemma StepBack.mark (ht : m.StepBack D M z t) (hz : m.Valid z) (hd : m.Contact D.other z) :
    m.Mark D M (m.flow z (-t)) t := by
  have hc : m.Contact D.other (m.flow (m.flow z (-t)) t) := by
    rwa [← hz.flow_add, neg_add_cancel, flow_zero]
  by_cases h : M = D
  · have g := ht.same h
    refine ⟨g.pos.le, iff_of_false g.pos.ne' (not_not.mpr h), hc, fun x hx => ?_⟩
    have hi := g.gap (-(-t + x)) ⟨by est [hx.2], by est [hx.1]⟩
    rwa [hz.flow_rev, interior_rev, neg_neg, hz.flow_add] at hi
  · obtain rfl := ht.different h
    exact ⟨le_rfl, iff_of_true rfl h, hc, fun _ hx => absurd hx.2 (not_lt.mpr hx.1.le)⟩

lemma Mark.stepBack (ht : m.Mark D M z t) (hz : m.Valid z) (hn : ¬ m.Interior z) :
    m.StepBack D M (m.flow z t) t := by
  refine ⟨?_, ht.zero_iff.mpr⟩
  rintro rfl
  refine ⟨ht.pos, ?_, fun x hx => ?_⟩
  · rwa [(hz.flow t).flow_rev, interior_rev, hz.flow_neg]
  · rw [(hz.flow t).flow_rev, interior_rev, ← hz.flow_add]
    exact ht.gap _ ⟨by est [hx.2], by est [hx.1]⟩

include e in
lemma trace_back (m : Wedge) (D M : Wall) (B : ℝ) :
    ∃ f : State → ℝ, ContinuousOn f (m.marks D B) ∧
      ∀ z ∈ m.marks D B, m.StepBack D M z (f z) := by
  by_cases h : M ≠ D
  · exact ⟨fun _ => 0, continuousOn_const, fun _ _ => ⟨fun g => (h g).elim, fun _ => rfl⟩⟩
  have hits : ∀ z ∈ m.marks D B, ∃ t, m.Hit z.rev t := by
    rintro z ⟨⟨hz, hf⟩, hd, hq, _⟩
    obtain ⟨t, ht, hn⟩ := hz.predecessor e hq hd hf
    apply hz.rev.exists_hit (neg_pos.mpr ht)
    rwa [hz.flow_rev, interior_rev, neg_neg]
  choose! f hf using hits
  refine ⟨f, ?_, fun z hz => ⟨fun _ => hf z hz, fun g => (h g).elim⟩⟩
  intro z hm I hI
  have hit := hf z hm
  have hv := hm.1.1.rev
  obtain ⟨F, hd⟩ := (hv.flow _).interior_or_contact.resolve_left hit.not_interior
  have g := hit.persist hv hm.2.1.not_interior hd hI
  apply mem_map.mpr
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [(State.continuous_rev.tendsto z).eventually g] with y hy
  intro hm
  obtain ⟨s, hs, hit, _⟩ := hy hm.1.1.rev hm.2.1.not_interior
  exact show f y ∈ I from (hit.unique (hf y hm)) ▸ hs

lemma Valid.flow_nonpos (hz : m.Valid z) (hq : z.q ≤ 0) (t : ℝ) :
    (m.flow z t).q ≤ 0 := by
  rw [hz.q_flow]
  exact mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg _)

lemma Valid.rev_escape (hz : m.Valid z) (he : m.Escape D z.rev) (t : ℝ) :
    m.Escape D (m.flow z t).rev := by
  have g := (hz.rev.escape_flow D (-t)).mpr he
  rwa [hz.flow_rev, neg_neg] at g

include e in
lemma Pos.compact_middle (hm : m.Pos) (D M : Wall) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧
      (∀ p ∈ K, p.1 ≤ 0 ∧ m.HalfGate D M p.1 p.2) ∧
      (∀ q v, q ≤ 0 → m.Gate D M q v → (q, v) ∈ K) := by
  obtain ⟨B, bound⟩ := hm.bounds_marks D
  obtain ⟨f, cf, hf⟩ := trace_back e m D M B
  let w z := m.flow z (-f z)
  have cw : ContinuousOn w (m.marks D B) :=
    fun z hz => hz.1.1.tendsto_flow tendsto_const_nhds continuousWithinAt_id (cf z hz).neg
  refine ⟨_, (((hm.compact_marks D B).image_of_continuousOn cw).inter_right
    (m.isClosed_contact M)).image (State.continuous_q.prodMk State.continuous_v), ?_, ?_⟩
  · rintro _ ⟨_, ⟨⟨z, hy, rfl⟩, hc⟩, rfl⟩
    have step := hf z hy
    obtain ⟨⟨hz, hd⟩, hg, hq, _⟩ := hy
    change m.Contact M (w z) at hc
    have hw : m.Valid (w z) := hz.flow _
    refine ⟨hz.flow_nonpos hq _, f z, ?_⟩
    change m.Mark _ _ (m.launch M (w z).q (w z).v) _ ∧ _
    rw [hw.launch_eq hc]
    refine ⟨step.mark hz hg, ?_⟩
    unfold w
    rwa [hz.direct_flow, neg_add_cancel]
  · intro q v hq gate
    obtain ⟨t, ht, hd⟩ := gate.forward
    have hc := m.contact_launch M q v
    have hz := hm.valid_launch M q v
    have he : m.Escape D (m.launch M q v).rev := by rw [rev_launch]; exact gate.backward.escape
    have hy := bound _ (hz.flow t) (hz.flow_nonpos hq t) ht.contact
      ((hz.direct_at D t).mpr hd) (hz.rev_escape he t)
    have time := (hf _ hy).unique (ht.stepBack hz hc.not_interior)
    exact ⟨_, ⟨⟨_, hy, by unfold w; rw [time, hz.flow_neg]⟩, hc⟩, rfl⟩

include e in
theorem Pos.compact_gates (hm : m.Pos) (D M : Wall) :
    IsCompact {p : ℝ × ℝ | p.1 ≤ 0 ∧ m.Gate D M p.1 p.2} := by
  obtain ⟨K, hk, hf, hb⟩ := hm.compact_middle e D M
  have he : {p : ℝ × ℝ | p.1 ≤ 0 ∧ m.Gate D M p.1 p.2} =
      K ∩ (fun p => (p.1, -p.2)) ⁻¹' K := by
    ext p
    constructor
    · rintro ⟨hq, gate⟩
      exact ⟨hb _ _ hq gate, hb _ _ hq gate.neg⟩
    · rintro ⟨hp, hr⟩
      exact ⟨(hf _ hp).1, (hf _ hp).2, (hf _ hr).2⟩
  rw [he]
  exact hk.inter_right (hk.isClosed.preimage (continuous_fst.prodMk continuous_snd.neg))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

/-! ## Collinear interface -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

theorem collinearSpec (e : EjectionSpec) (mass : Checks.Mass.Spec)
    (delay : DelaySpec) : CollinearSpec where
  tail := tailSpec
  passages := passageSpec e mass
  gates := {
    compact hm := hm.compact_gates e
    local_test hm := hm.local_test
    mark_persists hm := hm.mark_persists
    arc hm := hm.arc e mass delay
    exceptional_iff hm := hm.exceptional_iff e mass delay
  }
  arms_reach hm := hm.arms_reach e

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
