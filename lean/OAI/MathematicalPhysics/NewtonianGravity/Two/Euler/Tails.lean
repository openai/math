module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Escape
import Mathlib.Analysis.Calculus.LocalExtr.Basic

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Set Filter Real Auxiliary
open scoped Topology
variable {m : Wedge} {D : Wall} {s t : ℝ}

namespace Track
variable (a : Track m)

/-! ## Apocenters -/

lemma Y_zero (hd : m.Contact D (a.Z t)) : a.Y D t = 0 :=
  hd.y_eq (a.R t)

lemma interior_or (hs : a.φ D t ≤ m.theta D) :
    m.Interior (a.Z t) ∨ m.Contact D (a.Z t) :=
  or_iff_not_imp_right.mpr fun hn => (a.valid t).interior hn (a.clear_of_side hs)

lemma exists_apo (hst : s < t) (hs : m.Contact D (a.Z s))
    (ht : m.Contact D (a.Z t)) (hc : ∀ u ∈ Ioo s t, ¬ m.Contact D.other (a.Z u)) :
    ∃ u ∈ Ioo s t, m.Interior (a.Z u) ∧ a.Y' D u = 0 := by
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst.le)
    (fun x _ => (a.dY D x).continuousAt.continuousWithinAt)
  obtain ⟨x, hx, hi⟩ := a.hz.exists_interior hst
  have hp := (a.Y_pos (hi.not_contact D)).trans_le (hm (Ioo_subset_Icc_self hx))
  have hn : ¬ m.Contact D (a.Z u) := fun hd => hp.ne' (a.Y_zero hd)
  have hu : u ∈ Ioo s t := ⟨hu.1.lt_of_ne (by rintro rfl; exact hn hs),
    hu.2.lt_of_ne (by rintro rfl; exact hn ht)⟩
  have hi := (a.valid u).interior hn (hc u hu)
  have hm' := hm.isLocalMaxOn.isLocalMax (Icc_mem_nhds hu.1 hu.2)
  exact ⟨u, hu, hi, (mul_eq_zero.mp (hm'.hasDerivAt_eq_zero (a.dY D u))).resolve_left
    (a.τ'_pos hi).ne'⟩

lemma frequent_apo (he : m.Escape D a.z)
    (hf : ∃ᶠ t in atTop, m.Contact D (a.Z t)) :
    ∃ᶠ t in atTop, m.Interior (a.Z t) ∧ a.Y' D t = 0 := by
  obtain ⟨s, hd⟩ := he
  refine frequently_atTop.mpr fun b => ?_
  obtain ⟨t, ht, hs, hb⟩ := (hf.and_eventually
    ((eventually_gt_atTop s).and (eventually_ge_atTop b))).exists
  obtain ⟨v, hv, htv⟩ := (hf.and_eventually (eventually_gt_atTop t)).exists
  obtain ⟨u, hu, ha⟩ := a.exists_apo htv ht hv (fun _ hx => hd.clear _ (hs.trans hx.1))
  exact ⟨u, hb.trans hu.1.le, ha⟩

/-! ## Bound binary -/

lemma binary_sector (he : m.Escape D a.z) (hb : 2 * a.h < a.speed D ^ 2) :
    ∀ᶠ t in atTop, a.φ D t < m.theta D :=
  a.eventually_sector he hb.le (fun h => (hb.ne' h).elim)

lemma binary_contacts (he : m.Escape D a.z) (hb : 2 * a.h < a.speed D ^ 2) :
    ∃ᶠ t in atTop, m.Contact D (a.Z t) := by
  intro hn
  have hs := (a.binary_sector he hb).mono fun _ h => h.le
  have hi := (hn.and hs).mono fun _ h => (a.interior_or h.2).resolve_right h.1
  exact hb.ne' (a.free_motion he hb.le hi (a.tendsto_U (a.tendsto_τ he) hs hi)).1

lemma binary (he : m.Escape D a.z) (hb : 2 * a.h < a.speed D ^ 2) :
    m.BoundBinary D a.ρ a.z := by
  have hs := (a.binary_sector he hb).mono fun _ h => h.le
  have hc := a.binary_contacts he hb
  -- Inner Kepler binding energy
  let f (t : ℝ) := a.X' D t ^ 2 / 2 - a.h - a.far D t
  let L := a.speed D ^ 2 / 2 - a.h
  have hl : 0 < L := by est +zeta [hb]
  have hf : Tendsto f atTop (𝓝 L) := by
    rw [← sub_zero L]
    exact ((((a.tendsto_X' he).pow 2).div_const 2).sub_const a.h).sub
      (a.far_tendsto hs (a.tendsto_X he))
  have hK := a.pos.K0_pos D
  have hf' {t} (hi : m.Interior (a.Z t)) :
      f t + a.Y' D t ^ 2 / 2 = m.K0 D / a.Y D t := by
    est +zeta [a.energy D hi]
  refine ⟨⟨m.K0 D / (L/2), ?_⟩, hc, ?_⟩
  · change ∀ᶠ t in atTop, a.Y D t ≤ _
    filter_upwards [hs, hf.eventually (lt_mem_nhds (half_lt_self hl))] with t hs hf
    rcases a.interior_or hs with hi | hd
    · est [hf' hi, a.Y_pos (hi.not_contact D), hl, hf]
    · rw [a.Y_zero hd]
      exact (div_pos hK (half_pos hl)).le
  · choose t ht hi using fun n : ℕ => frequently_atTop.mp (a.frequent_apo he hc) n
    have ht : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    refine ⟨t, ht, hi, ?_⟩
    change Tendsto (fun n => a.Y D (t n)) atTop (𝓝 (m.K0 D / L))
    refine (tendsto_const_nhds.div (hf.comp ht) hl.ne').congr fun n => ?_
    obtain ⟨hi, hy⟩ := hi n
    change m.K0 D / f (t n) = _
    est [hf' hi, hy, hK, a.Y_pos (hi.not_contact D)]

/-! ## Threshold

On the strict side, comparison of kinetic energy and outer energy
rules out apocenters sufficiently late: at an apocenter E would
already exceed its limit (but E is increasing). Thus no late contacts
either; the eventually interior motion has potential tending to zero
and the kinetic energy shows Y' tends to zero. Therefore `Y/X` tends
to zero. Now energy gives `Y (Y')² → 2 K0` (using E's bound again);
a final application of l'Hôpital gives the stated asymptotics.
-/

lemma eventually_Estar (he : m.Escape D a.z)
    (hs : ∀ᶠ t in atTop, a.φ D t ≤ m.theta D) :
    ∀ᶠ t in atTop, a.E D (m.Hstar D) t ≤ a.speed D ^ 2 / 2 := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hs.and (a.eventually_speed_lt he))
  have hp := a.speed_nonneg he
  filter_upwards [eventually_ge_atTop b] with t ht
  exact a.Estar_upper he (fun s h => (hb s (ht.trans h)).1)
    (fun s h => hp.trans (hb s (ht.trans h)).2.le)

private lemma threshold_interior (he : m.Escape D a.z)
    (hb : 2 * a.h = a.speed D ^ 2)
    (hs : ∀ᶠ t in atTop, a.φ D t ≤ m.theta D) :
    ∀ᶠ t in atTop, m.Interior (a.Z t) := by
  have hn : ∀ᶠ t in atTop, ¬ m.Contact D (a.Z t) := by
    by_contra hf
    have hf := a.frequent_apo he hf
    obtain ⟨t, ⟨hi, hy⟩, hs, h⟩ := (hf.and_eventually (hs.and (a.eventually_Estar he hs))).exists
    unfold E at h
    exact (a.Hstar_lt hs hi).not_ge (by est [hb, hy, h, a.kinetic D hi])
  exact (hs.and hn).mono fun _ h => (a.interior_or h.1).resolve_right h.2

private lemma threshold_bound (hb : 2 * a.h = a.speed D ^ 2)
    (hs : a.φ D t ≤ m.theta D) (hi : m.Interior (a.Z t))
    (hu : a.E D (m.Hstar D) t ≤ a.speed D ^ 2 / 2)
    (hl : a.speed D ^ 2 ≤ a.X' D t ^ 2) :
    let r := a.Y D t / a.X D t
    a.Y D t * a.Y' D t ^ 2 / 2 ∈
      Icc (m.K0 D - m.Hstar D * r) (m.K0 D + m.F D (tan (m.theta D)) * r) := by
  dsimp
  unfold E at hu
  have hy := a.Y_pos (hi.not_contact D)
  constructor
  · est [hb, hu, hy, a.X_pos D t, a.energy D hi, (a.far_bounds hs).1]
  · est [hb, hl, hy, a.X_pos D t, a.energy D hi, (a.far_bounds hs).2]

private lemma threshold_limit (he : m.Escape D a.z)
    (hb : 2 * a.h = a.speed D ^ 2) (hp : 0 < a.speed D)
    (hs : ∀ᶠ t in atTop, a.φ D t ≤ m.theta D)
    (hi : ∀ᶠ t in atTop, m.Interior (a.Z t)) :
    Tendsto (fun t => √(a.Y D t) * a.Y' D t) atTop (𝓝 (2 * √(m.K0 D / 2))) := by
  have ht := a.tendsto_τ he
  have hr := a.ratio_zero he hp (a.free_motion he hb.le hi (a.tendsto_U ht hs hi)).2
  have hm (c : ℝ) := (hr.const_mul c).const_add (m.K0 D)
  simp only [mul_zero, add_zero] at hm
  have band := ((hs.and hi).and ((a.eventually_Estar he hs).and
    (a.eventually_speed_lt he))).mono fun t h =>
      a.threshold_bound hb h.1.1 h.1.2 h.2.1 (pow_le_pow_left₀ hp.le h.2.2.le _)
  have hk : Tendsto (fun t => a.Y D t * a.Y' D t ^ 2 / 2) atTop (𝓝 (m.K0 D)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hm (-m.Hstar D)) (hm _)
      (band.mono fun t h => by rw [neg_mul, ← sub_eq_add_neg]; exact h.1)
      (band.mono fun _ h => h.2)
  have hK := a.pos.K0_pos D
  rw [show 2 * √(m.K0 D / 2) = √(2 * m.K0 D) by est [hK]]
  refine (hk.const_mul 2).sqrt.congr' ?_
  filter_upwards [hi, (a.attractive_Y hs hi).nonneg ht] with t hi hn
  est [a.Y_pos (hi.not_contact D), hn]

private lemma dY_rpow (hy : 0 < a.Y D t) :
    HasDerivAt (fun t => √(a.Y D t) ^ 3)
      (a.τ' t * (3/2 * (√(a.Y D t) * a.Y' D t))) t := by
  refine (((a.dY D t).sqrt hy.ne').pow 3).congr_deriv ?_
  norm_num
  est [hy]

lemma threshold (he : m.Escape D a.z) (hb : a.h = 1/2) (hv : a.speed D = 1) :
    m.Threshold D a.ρ a.z := by
  have hb : 2 * a.h = a.speed D ^ 2 := by est [hb, hv]
  have hp := zero_lt_one.trans_eq hv.symm
  have hs := (a.eventually_sector he hb.le (fun _ => hp)).mono fun _ h => h.le
  have hi := a.threshold_interior he hb hs
  have hy := (a.attractive_Y hs hi).tends (a.tendsto_τ he)
  have hy' := hy.eventually (eventually_gt_atTop 0)
  let c := √(m.K0 D / 2)
  have hc2 : c ^ 2 = m.K0 D / 2 := sq_sqrt (half_pos (a.pos.K0_pos D)).le
  have hc : 0 < c := sqrt_pos_of_pos (half_pos (a.pos.K0_pos D))
  have hl := a.threshold_limit he hb hp hs hi
  have hr : Tendsto (fun t => √(a.Y D t) ^ 3 / a.X D t) atTop (𝓝 (3 * c)) := by
    rw [show 3 * c = (3/2 * (2 * c)) / a.speed D by est [hv]]
    exact a.ratio_X he hp (hy'.mono fun _ => a.dY_rpow) (hl.const_mul (3/2))
  refine ⟨hi, fun t => c / √(a.Y D t), ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hy),
        hy'.mono fun _ h => div_pos hc (sqrt_pos_of_pos h)⟩
  · rw [show m.K0 D / 6 = c ^ 3 / (3 * c) by est [hc, hc2]]
    refine (tendsto_const_nhds.div hr (by est [hc])).congr fun t => ?_
    simp only [Pi.div_apply]
    rw [div_div_eq_mul_div, div_pow, div_mul_eq_mul_div]
  · rw [← hc2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy'] with t hy
    rw [div_pow, sq_sqrt hy.le]
    exact (div_mul_cancel₀ _ hy.ne').symm
  · have h : Tendsto (fun t => √(a.Y D t) * a.Y' D t / c) atTop (𝓝 (2*c/c)) :=
      hl.div_const c
    rw [mul_div_cancel_right₀ _ hc.ne'] at h
    refine h.congr fun t => ?_
    rw [div_div_eq_mul_div, mul_comm]

/-! ## Hyperbolic test -/

lemma hyper_iff :
    m.Hyper D a.z ↔ m.Escape D a.z ∧ 0 < a.speed D ∧ 2 * a.h < a.speed D ^ 2 := by
  unfold speed h
  rw [m.speed_pos_iff D _ a.hρ, m.lt_speed_sq_iff D _ a.hρ]
  exact ⟨fun ⟨he, hp, hq⟩ => ⟨he, hp, hq⟩, fun ⟨he, hp, hq⟩ => ⟨he, hp, hq⟩⟩

/-- Strict test for bound-binary hyperbolic escape. -/
structure Test (a : Track m) (D : Wall) (t : ℝ) : Prop where
  side : a.φ D t < m.theta D
  pos : 0 < a.X' D t
  energy : max 0 a.h < a.E D (m.Hstar D) t

lemma eventually_test (hh : m.Hyper D a.z) : ∀ᶠ t in atTop, a.Test D t := by
  obtain ⟨he, hp, hb⟩ := a.hyper_iff.mp hh
  have hl : max 0 a.h < a.speed D ^ 2 / 2 := by est [hp, hb]
  filter_upwards [a.binary_sector he hb, a.eventually_speed_lt he,
    (a.E_tendsto he (m.Hstar D)).eventually (lt_mem_nhds hl)] with t hs hv h
  exact ⟨hs, hp.trans hv, h⟩

namespace Test
variable {a} (h : a.Test D s)
include h

private lemma sector_end (hst : s ≤ t) (hs : ∀ u ∈ Icc s t, a.φ D u ≤ m.theta D) :
    0 < a.X' D t ∧ max 0 a.h < a.E D (m.Hstar D) t := by
  have hc u hu := a.clear_of_side (hs u hu)
  have ha := (a.anti_X' ordConnected_Icc hc).antitoneOn
  have hm (u : ℝ) (hu : u ∈ Icc s t) (hv : 0 ≤ a.X' D u) :
      max 0 a.h < a.E D (m.Hstar D) u := by
    have sub := Icc_subset_Icc (le_refl s) hu.2
    exact h.energy.trans_le (a.mono_Estar ordConnected_Icc
      (fun x hx => hs x (sub hx))
      (fun _ hx => hv.trans (ha (sub hx) hu hx.2))
      (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1)
  rcases lt_or_ge 0 (a.X' D t) with hp | hn
  · exact ⟨hp, hm t (right_mem_Icc.mpr hst) hp.le⟩
  · obtain ⟨u, hu, hz⟩ := intermediate_value_Icc' hst
      (fun x hx => (a.dX' (hc x hx)).continuousAt.continuousWithinAt)
      (show 0 ∈ Icc (a.X' D t) (a.X' D s) from ⟨hn, h.pos.le⟩)
    exfalso
    apply (hm u hu hz.ge).not_ge
    rw [E, hz]
    est [a.X_pos D u, a.pos.Hstar_pos D]

lemma persists (hst : s ≤ t) : a.Test D t := by
  have hs (t : ℝ) (hst : s ≤ t) : a.φ D t < m.theta D := by
    by_contra! hn
    obtain ⟨u, hu, he, hv, hl⟩ := a.first_euler hst h.side hn
    have hr x (hx : x ∈ Icc s u) : a.φ D x ≤ m.theta D := by
      rcases hx.2.eq_or_lt with rfl | h
      · exact he.le
      · exact (hl x ⟨hx.1, h⟩).le
    obtain ⟨hp, hg⟩ := h.sector_end hu.1.le hr
    exact hg.not_ge ((a.Estar_euler he hv hp.le).trans (by est [a.pos.cos_theta_sq_lt D]))
  obtain ⟨hp, hg⟩ := h.sector_end hst (fun x hx => (hs x hx.1).le)
  exact ⟨hs t hst, hp, hg⟩

lemma direct : m.Direct D a.z s :=
  ⟨fun _ ht => a.clear_of_side (h.persists ht.le).side.le,
    fun _ ht => (m.X'_nonneg_iff D _ _ a.hρ).mp (h.persists ht.le).pos.le⟩

lemma E_le : a.E D (m.Hstar D) s ≤ a.speed D ^ 2 / 2 :=
  a.Estar_upper h.direct.escape (fun _ ht => (h.persists ht).side.le)
    (fun _ ht => (h.persists ht).pos.le)

lemma hyper : m.Hyper D a.z := by
  have hp := h.energy.trans_le h.E_le
  exact a.hyper_iff.mpr ⟨h.direct.escape, by est [hp, a.speed_nonneg h.direct.escape],
    by est [hp]⟩

end Test
end Track

/-! ## Stability -/

variable {z : State}

lemma Valid.continuousAt_flow (hz : m.Valid z) (t : ℝ) :
    ContinuousAt (fun y => m.flow y t) z :=
  hz.tendsto_flow tendsto_const_nhds tendsto_id tendsto_const_nhds

lemma Valid.continuousAt_X (hz : m.Valid z) (D : Wall) (t : ℝ) :
    ContinuousAt (fun y => m.X D 1 y t) z :=
  have hr := hz.tendsto_R tendsto_const_nhds tendsto_id (tendsto_const_nhds (x := t))
  have h := (tendsto_const_nhds (x := m)).prodMk_nhds
    (((tendsto_const_nhds (x := (1 : ℝ))).mul hr).prodMk_nhds (hz.continuousAt_flow t))
  have hh := (hz.pos.analyticAt_x D _ _).continuousAt.tendsto.comp h
  hh

lemma Valid.continuousAt_X' (hz : m.Valid z) (hd : ¬ m.Contact D.other (m.flow z t)) :
    ContinuousAt (fun y => m.X' D 1 y t) z :=
  hz.tendsto_X' zero_lt_one hd tendsto_const_nhds tendsto_id tendsto_const_nhds tendsto_const_nhds

lemma Valid.near_test (hz : m.Valid z) (h : hz.track.Test D t)
    {b : ℝ} (hb : b < hz.track.E D (m.Hstar D) t) :
    ∀ᶠ y in 𝓝 z, ∀ hy : m.Valid y,
      hy.track.Test D t ∧ b < hy.track.E D (m.Hstar D) t := by
  have hv := hz.continuousAt_X' (hz.track.clear_of_side h.side.le)
  have hs : ContinuousAt (fun y => m.ang D (m.flow y t).theta) z :=
    (fix_left (hz.pos.analyticAt_ang D _)).continuousAt.tendsto.comp
      (State.continuous_theta.continuousAt.tendsto.comp (hz.continuousAt_flow t))
  let f (y : State) := m.X' D 1 y t ^ 2 / 2 - m.Hstar D / m.X D 1 y t
  have hf : ContinuousAt f z :=
    ((hv.pow 2).div_const 2).sub (continuousAt_const.div (hz.continuousAt_X D t)
      (hz.X_pos zero_lt_one D t).ne')
  have hg : ContinuousAt (fun y : State => max 0 (y.q / 1^2)) z :=
    continuousAt_const.max (State.continuous_q.continuousAt.div_const _)
  filter_upwards [hs.eventually (gt_mem_nhds h.side), hv.eventually (lt_mem_nhds h.pos),
    hg.tendsto.eventually_lt hf h.energy, hf.eventually (lt_mem_nhds hb)]
    with y hs hv hg hb hy
  exact ⟨⟨hs, hv, hg⟩, hb⟩

lemma Valid.near_hyper (hz : m.Valid z) (hh : m.Hyper D z)
    {b : ℝ} (hb : b < m.speed D 1 z) :
    ∀ᶠ y in 𝓝 z, m.Valid y → m.Hyper D y ∧ b < m.speed D 1 y := by
  let c := (max b 0)^2 / 2
  have hc : c < m.speed D 1 z ^ 2 / 2 := by est +zeta [hb, hh.pos]
  obtain ⟨_, ht, hb⟩ := ((hz.track.eventually_test hh).and
    ((hz.track.E_tendsto hh.escape (m.Hstar D)).eventually (lt_mem_nhds hc))).exists
  filter_upwards [hz.near_test ht hb] with y h hy
  obtain ⟨ht, hb⟩ := h hy
  have h' : c < m.speed D 1 y ^ 2 / 2 := hb.trans_le ht.E_le
  have hp : 0 < m.speed D 1 y := ht.hyper.pos
  exact ⟨ht.hyper, by est +zeta [h', hp]⟩

lemma Valid.speed_upper (hz : m.Valid z) (hd : m.Direct D z t)
    {b : ℝ} (hb : m.speed D 1 z < b) :
    ∀ᶠ y in 𝓝 z, m.Valid y → m.Direct D y t → m.speed D 1 y < b := by
  obtain ⟨s, hv, hs⟩ := (((hz.track.tendsto_X' hd.escape).eventually (gt_mem_nhds hb)).and
    (eventually_gt_atTop t)).exists
  exact ((hz.continuousAt_X' (hd.clear s hs)).eventually (gt_mem_nhds hv)).mono
    fun _ hv hy hd => (hy.track.speed_lt hd hs).trans hv

lemma Valid.continuous_speed (hz : m.Valid z) (hh : m.Hyper D z) :
    ContinuousWithinAt (m.speed D 1) {y | m.Valid y} z := by
  obtain ⟨t, ht⟩ := (hz.track.eventually_test hh).exists
  refine tendsto_order.2 ⟨fun b hb => eventually_nhdsWithin_iff.mpr
    ((hz.near_hyper hh hb).mono fun _ h hy => (h hy).2), fun b hb => ?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hz.near_test ht ht.energy, hz.speed_upper ht.direct hb] with y ht hb hy
  exact hb hy (ht hy).1.direct

lemma Valid.continuous_direct (hz : m.Valid z) (hd : m.Direct D z t)
    (hq : z.q ≤ 0) :
    ContinuousWithinAt (m.speed D 1) {y | m.Valid y ∧ m.Direct D y t} z := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => eventually_nhdsWithin_iff.mpr
    ((hz.speed_upper hd hb).mono fun _ h hy => h hy.1 hy.2)⟩
  apply eventually_nhdsWithin_iff.mpr
  rcases lt_or_ge b 0 with hn | hn
  · exact Eventually.of_forall fun _ h => hn.trans_le (h.1.track.speed_nonneg h.2.escape)
  · have hh : m.Hyper D z := ⟨hd.escape, hn.trans_lt hb, by est [hn, hb, hq]⟩
    exact (hz.near_hyper hh hb).mono fun _ h hy => (h hy.1).2

namespace Auxiliary

lemma tube_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hk : IsCompact K) {P : X → Y → Prop}
    (h : ∀ t ∈ K, ∀ᶠ p : X × Y in 𝓝 (x, t), P p.1 p.2) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ᶠ y in 𝓝 x, ∀ t ∈ V, P y t := by
  have hs : {x} ×ˢ K ⊆ interior {p | P p.1 p.2} := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    obtain rfl : z = x := hz
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨U, V, hu, hv, hx, hk, hs⟩ :=
    generalized_tube_lemma isCompact_singleton hk _root_.isOpen_interior hs
  refine ⟨V, hv, hk, ?_⟩
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with y hy t ht
  exact show (y, t) ∈ {p : X × Y | P p.1 p.2} from interior_subset (hs ⟨hy, ht⟩)

lemma tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hk : IsCompact K) {P : X → Y → Prop}
    (h : ∀ t ∈ K, ∀ᶠ p : X × Y in 𝓝 (x, t), P p.1 p.2) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ K, P y t :=
  let ⟨_, _, hs, he⟩ := tube_open hk h
  he.mono fun _ h t ht => h t (hs ht)

end Auxiliary

lemma Valid.open_direct (hz : m.Valid z) (hh : m.Hyper D z) (hc : m.Clear D z t)
    (hn : ¬ m.Contact D.other (m.flow z t)) :
    ∀ᶠ y in 𝓝 z, m.Valid y → m.Direct D y t := by
  obtain ⟨s, hs⟩ := (hz.track.eventually_test hh).exists
  have hgap : ∀ᶠ y in 𝓝 z, ∀ u ∈ Icc t s, ¬ m.Contact D.other (m.flow y u) := by
    refine tube isCompact_Icc fun u hu => ?_
    have h : ¬ m.Contact D.other (m.flow z u) := by
      rcases hu.1.eq_or_lt with rfl | h
      · exact hn
      · exact hc u h
    have ht := hz.tendsto_flow tendsto_const_nhds
      (continuous_fst.continuousAt (x := (z, u))).tendsto
      continuous_snd.continuousAt
    exact ht.eventually ((m.isClosed_contact D.other).isOpen_compl.mem_nhds h)
  filter_upwards [hgap, hz.near_test hs hs.energy] with y hgap hs hy
  have hd := (hs hy).1.direct
  refine hy.track.direct_of_time ?_ (hy.track.tendsto_τ hd.escape)
  intro u hu
  rcases le_or_gt u s with h | h
  · exact hgap u ⟨hu.le, h⟩
  · exact hd.clear u h

/-! ## Large v -/

lemma Valid.cos_lower (hz : m.Valid z) (hs : m.ang D z.theta ≤ m.theta D) :
    cos (m.theta D) ≤ cos (m.ang D z.theta) :=
  cos_le_cos_of_nonneg_of_le_pi (hz.ang_mem D).1
    (by est [hz.pos.theta_lt D, hz.pos.alpha_lt, pi_pos]) hs

lemma Valid.sin_lower (hz : m.Valid z) (hs : m.theta D ≤ m.ang D z.theta) :
    sin (m.theta D) ≤ sin (m.ang D z.theta) :=
  sin_le_sin_of_le_of_le_pi_div_two (by est [hz.pos.theta_pos D, pi_pos])
    ((hz.ang_mem D).2.trans hz.pos.alpha_lt.le) hs

private lemma Pos.large_x' (hm : m.Pos) (D : Wall) :
    ∃ B, ∀ z : State, m.Valid z → z.q ≤ 0 → m.ang D z.theta ≤ m.theta D → B < z.v →
      m.bStar < m.x' D 1 z := by
  obtain ⟨C, hc⟩ := hm.exists_bound_n 0
  refine ⟨(1 + C / sin (m.theta D.other)) / cos (m.theta D),
    fun z hz hq hs hv => ?_⟩
  have hn := hc z hz hq
  have hsin := hz.sin_lower (D := D.other)
    (by rw [theta_other, ang_other]; exact sub_le_sub_left hs _)
  have sp := hm.sin_theta_pos D.other
  have cp := hm.cos_theta_pos D
  have h₁ : D.sgn * z.n / sin (m.ang D.other z.theta) ≤ C / sin (m.theta D.other) := by
    exact div_le_div₀ (by est [hn]) (by est [hn, D.sgn_sq]) sp hsin
  have h₂ : 1 + C / sin (m.theta D.other) < z.v * cos (m.ang D z.theta) := by
    est [hz.cos_lower hs, sp, cp, hn, hv]
  rw [x']
  est [h₁, h₂, hm.bStar_pos]

lemma Pos.large_test (hm : m.Pos) (D : Wall) :
    ∃ B, ∀ z : State, ∀ hz : m.Valid z, z.q ≤ 0 → m.ang D z.theta < m.theta D → B < z.v →
      hz.track.Test D 0 := by
  obtain ⟨B, hb⟩ := hm.large_x' D
  refine ⟨B, fun z hz hq hs hv => ?_⟩
  have hx := hb z hz hq hs.le hv
  have hu : m.Hstar D / cos (m.ang D z.theta) < m.star := by
    rw [hm.Hstar_eq]
    apply (div_lt_iff₀ (hz.cos_pos D)).mpr
    est [hz.cos_lower hs.le, hm.cos_theta_pos D, hm.cos_theta_sq_lt D, hm.star_pos]
  constructor
  · change m.ang D (m.flow z 0).theta < _
    rwa [flow_zero]
  · change 0 < m.X' D 1 z 0
    rw [X'_zero]
    exact hm.bStar_pos.trans hx
  · change max 0 (z.q / 1^2) < m.X' D 1 z 0 ^ 2 / 2 - m.Hstar D / m.X D 1 z 0
    rw [X'_zero, X_zero, x, one_pow, one_mul]
    est [hu, hq, hm.bStar_pos, hm.bStar_sq, hx]

/-! ## The radial variable on zero energy -/

lemma Valid.dv_zero (hz : m.Valid z) (hq : z.q = 0) (t : ℝ) :
    HasDerivAt (fun s => (m.flow z s).v)
      ((m.flow z t).slow * m.u (m.flow z t) / 2) t := by
  have h := hz.hasDerivAt_v t
  rwa [Wedge.field_v, hz.q_flow_zero hq, mul_zero, zero_div, add_zero] at h

lemma Valid.monotone_v (hz : m.Valid z) (hq : z.q = 0) :
    Monotone (fun t => (m.flow z t).v) :=
  monotoneOn_univ.mp (mono_deriv ordConnected_univ fun t _ =>
    ⟨_, hz.dv_zero hq t, by est [(m.flow z t).slow_pos, (hz.flow t).u_nonneg]⟩)

lemma Valid.euler_of_flow (hz : m.Valid z) {v : ℝ} (hv : v ^ 2 = 1)
    (he : m.flow z t = m.euler v) : z = m.euler v := by
  calc
    z = m.flow (m.flow z t) (-t) := (hz.flow_neg t).symm
    _ = _ := by rw [he, hz.pos.flow_euler hv]

lemma Valid.energy_euler (hz : m.Valid z) (hq : z.q = 0)
    (he : z.theta = m.theta .A) :
    z.v ^ 2 + m.w z ^ 2 = 1 := by
  have hi : m.Interior z := by rw [Interior, he]; exact hz.pos.theta_mem _
  rw [hz.energy hi, hq, he, add_zero]
  exact div_self hz.pos.star_pos.ne'

lemma Valid.euler_of_equal (hz : m.Valid z) (hq : z.q = 0) (hst : s < t)
    (he : (m.flow z s).v = (m.flow z t).v) :
    z = m.euler z.v ∧ z.v ^ 2 = 1 := by
  have hm := hz.monotone_v hq
  have hc (x : ℝ) (hx : x ∈ Ioo s t) :
      m.Interior (m.flow z x) ∧ m.w (m.flow z x) = 0 := by
    have hd : HasDerivAt (fun y => (m.flow z y).v) 0 x := by
      apply (hasDerivAt_const x ((m.flow z s).v)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact le_antisymm ((hm hy.2.le).trans_eq he.symm) (hm hy.1.le)
    have hv := hz.flow x
    have hu : m.u (m.flow z x) = 0 := by
      est [hd.unique (hz.dv_zero hq x), (m.flow z x).slow_pos]
    rcases hv.interior_or_contact with hi | ⟨D, hd⟩
    · rw [hv.u_eq hi] at hu
      exact ⟨hi, by est [hu, hv.pos.reg_pos hi]⟩
    · exact ((hv.u_pos hd).ne' hu).elim
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hst
  obtain ⟨hi, hw⟩ := hc x hx
  have hd : HasDerivAt (fun y => m.w (m.flow z y)) 0 x := by
    apply (hasDerivAt_const x 0).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hc y hy).2
  have hv := hz.flow x
  have hθ := hz.pos.eq_theta hi (by
    est [hd.unique (hz.hasDerivAt_w hi), hw, hv.rate_pos hi, hz.pos.star_pos])
  have hs : (m.flow z x).v ^ 2 = 1 := by
    est [hv.energy_euler (hz.q_flow_zero hq x) hθ, hw]
  have hn : (m.flow z x).n = 0 := by rw [← hv.reg_mul_w, hw, mul_zero]
  rw [hz.euler_of_flow hs (State.ext (hz.q_flow_zero hq x) hθ rfl hn)]
  exact ⟨rfl, hs⟩

lemma Valid.euler_sq (hz : m.Valid z) {v : ℝ} (he : z = m.euler v) : v ^ 2 = 1 := by
  subst z
  have h := hz.energy_euler rfl rfl
  simpa only [v_euler, w_euler, zero_pow (by decide : 2 ≠ 0), add_zero] using h

/-- Nonstationary orbit on zero energy. -/
structure Running (m : Wedge) (z : State) : Prop extends Valid m z where
  zero : z.q = 0
  ne : z ≠ m.euler z.v

lemma Running.strict (hz : m.Running z) :
    StrictMono (fun t => (m.flow z t).v) :=
  fun _ _ h => (hz.monotone_v hz.zero h.le).lt_of_ne fun he =>
    hz.ne (hz.euler_of_equal hz.zero h he).1

lemma Running.rev (hz : m.Running z) : m.Running z.rev := by
  refine ⟨hz.toValid.rev, hz.zero, fun he => ?_⟩
  exact hz.ne (by simpa only [State.rev_rev, rev_euler, State.v_rev, neg_neg]
    using congrArg State.rev he)

lemma Running.flow (hz : m.Running z) (t : ℝ) : m.Running (m.flow z t) := by
  have hv := hz.toValid.flow t
  refine ⟨hv, hz.q_flow_zero hz.zero t, fun he => hz.ne ?_⟩
  rw [hz.euler_of_flow (hv.euler_sq he) he, v_euler]

lemma Valid.running (hz : m.Valid z) (hq : z.q = 0) (hs : m.ang D z.theta < m.theta D) :
    m.Running z := by
  refine ⟨hz, hq, fun he => ?_⟩
  rw [he, theta_euler, ang_theta] at hs
  exact lt_irrefl _ hs

/-- If q tends to zero and v has a (finite) limit, the state tends
to an Euler rest point. -/
lemma Valid.tendsto_euler (hz : m.Valid z)
    (hq : Tendsto (fun t => (m.flow z t).q) atTop (𝓝 0))
    {L : ℝ} (hv : Tendsto (fun t => (m.flow z t).v) atTop (𝓝 L)) :
    Tendsto (m.flow z) atTop (𝓝 (m.euler L)) ∧ L ^ 2 = 1 := by
  suffices h : Tendsto (m.flow z) atTop (𝓝 (m.euler L)) from
    ⟨h, (m.isClosed_valid.mem_of_tendsto h (Eventually.of_forall hz.flow)).euler_sq rfl⟩
  obtain ⟨Q, hQ⟩ := exists_gt |(0 : ℝ)|
  obtain ⟨B, hB⟩ := exists_gt |L|
  refine (hz.pos.compact_valid Q B).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hq.abs.eventually (gt_mem_nhds hQ),
      hv.abs.eventually (gt_mem_nhds hB)] with t hq hv
    exact ⟨hz.flow t, hq.le, hv.le⟩
  rintro y ⟨hy, -⟩ hc
  obtain ⟨r, h, hr⟩ := hc.exists_seq_tendsto
  have hq : y.q = 0 := tendsto_nhds_unique
    (State.continuous_q.continuousAt.tendsto.comp h) (hq.comp hr)
  have hconst (t : ℝ) : (m.flow y t).v = L := by
    have h' := hy.tendsto_flow tendsto_const_nhds h (tendsto_const_nhds (x := t))
    refine tendsto_nhds_unique (State.continuous_v.continuousAt.tendsto.comp h') ?_
    exact (hv.comp (tendsto_atTop_add_const_right _ t hr)).congr
      fun _ => congrArg State.v (hz.flow_add _ _)
  rw [← hconst 0, flow_zero]
  exact (hy.euler_of_equal hq zero_lt_one ((hconst 0).trans (hconst 1).symm)).1

lemma Valid.radial_cases (hz : m.Valid z) (hq : z.q = 0) :
    Tendsto (fun t => (m.flow z t).v) atTop atTop ∨
      ∃ L : ℝ, Tendsto (m.flow z) atTop (𝓝 (m.euler L)) ∧ L ^ 2 = 1 := by
  have hr : Rising (fun t => (m.flow z t).v) :=
    ⟨0, (hz.monotone_v hq).monotoneOn _⟩
  by_cases hb : Capped (fun t => (m.flow z t).v)
  · obtain ⟨L, hl⟩ := hr.limit hb
    exact .inr ⟨L, hz.tendsto_euler
      (tendsto_const_nhds.congr (fun t => (hz.q_flow_zero hq t).symm)) hl⟩
  · exact .inl (hr.top hb)

lemma Running.v_top (hz : m.Running z) (hv : 1 ≤ z.v) :
    Tendsto (fun t => (m.flow z t).v) atTop atTop := by
  refine (hz.radial_cases hz.zero).resolve_right ?_
  rintro ⟨L, hl, hs⟩
  have hl' := State.continuous_v.continuousAt.tendsto.comp hl
  have hu : (m.flow z 1).v ≤ L :=
    ge_of_tendsto hl' ((eventually_gt_atTop 1).mono fun _ ht => (hz.strict ht).le)
  have hm := hz.strict zero_lt_one
  dsimp at hm
  rw [flow_zero] at hm
  exact hm.not_ge (by est [hv, hu, hs])

lemma Running.side (hz : m.Running z) (hv : 1 ≤ z.v) (hs : m.ang D z.theta < m.theta D)
    (ht : 0 ≤ t) : m.ang D (m.flow z t).theta < m.theta D := by
  have h0 : hz.track.φ D 0 < m.theta D := by
    change m.ang D (m.flow z 0).theta < _
    rwa [flow_zero]
  by_contra! hn
  obtain ⟨s, h, he, -⟩ := hz.track.first_euler ht h0 hn
  have hsq := (hz.flow s).energy_euler (hz.flow s).zero (hz.track.theta_euler he)
  have hl := hz.strict h.1
  dsimp at hl
  rw [flow_zero] at hl
  exact hl.not_ge (by est [hsq, hv])

lemma Valid.hyper_flow (hz : m.Valid z) (D : Wall) (s : ℝ) :
    m.Hyper D (m.flow z s) ↔ m.Hyper D z := by
  by_cases he : m.Escape D z
  · exact hz.hyper_flow_of_limits he (hz.track.limits he) s
  · exact iff_of_false (fun hh => he ((hz.escape_flow D s).mp hh.escape))
      (fun hh => he hh.escape)

lemma Valid.zero_exit (hz : m.Valid z) (hq : z.q = 0) (hv : 1 ≤ z.v)
    (hs : m.ang D z.theta < m.theta D) :
    m.Hyper D z ∧ m.Direct D z 0 := by
  have hr := hz.running hq hs
  obtain ⟨B, hb⟩ := hz.pos.large_test D
  obtain ⟨s, hs', h⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((hr.v_top hv).eventually (eventually_gt_atTop B))).exists
  have ht := hb _ (hz.flow s) (hr.flow s).zero.le (hr.side hv hs hs') h
  have hh := (hz.hyper_flow D s).mp ht.hyper
  have hc : m.Clear D z 0 := fun _ hu => hz.track.clear_of_side (hr.side hv hs hu.le).le
  exact ⟨hh, hz.track.direct_of_time hc (hz.track.tendsto_τ hh.escape)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Wedge

theorem tailSpec : TailSpec where
  limits hz he hr := Track.limits ⟨_, _, hz, hr⟩ he
  binary {m} {z} {D} {_} hz he hb hr :=
    Track.binary ⟨_, _, hz, hr⟩ he ((m.lt_speed_sq_iff D z hr).mpr hb)
  threshold hz he hr := Track.threshold ⟨_, _, hz, hr⟩ he
  strictAnti hz hc hr := Track.anti ⟨_, _, hz, hr⟩ hc
  strictMono hz hd hr := Track.mono ⟨_, _, hz, hr⟩ hd
  of_unbounded hz hc hr := Track.direct_of_unbounded ⟨_, _, hz, hr⟩ hc
  isClosed_direct := isClosed_direct
  open_hyper hz hh := (hz.near_hyper hh hh.pos).mono fun _ h hy => (h hy).1
  open_direct := Valid.open_direct
  continuous_speed := Valid.continuous_speed
  continuous_direct := Valid.continuous_direct
  zero_exit := Valid.zero_exit

/-! ## Endpoints -/

namespace Wedge
open Set Filter Real
open scoped Topology

@[expose] def ToEuler (m : Wedge) (z : State) (L : ℝ) : Prop :=
  Tendsto (m.flow z) atTop (𝓝 (m.euler L))

variable {m : Wedge} {z : State} {L : ℝ} {D : Wall}

lemma ToEuler.v_limit (he : m.ToEuler z L) :
    Tendsto (fun t => (m.flow z t).v) atTop (𝓝 L) :=
  State.continuous_v.continuousAt.tendsto.comp he

lemma ToEuler.valid (he : m.ToEuler z L) (hz : m.Valid z) :
    m.Valid (m.euler L) :=
  m.isClosed_valid.mem_of_tendsto he (Eventually.of_forall hz.flow)

lemma ToEuler.sq (he : m.ToEuler z L) (hz : m.Valid z) : L ^ 2 = 1 :=
  (he.valid hz).euler_sq rfl

lemma ToEuler.v_lt (he : m.ToEuler z L) (hz : m.Running z) (t : ℝ) :
    (m.flow z t).v < L :=
  let ⟨u, hu⟩ := exists_gt t
  (hz.strict hu).trans_le (ge_of_tendsto he.v_limit
    ((eventually_gt_atTop u).mono fun _ h => (hz.strict h).le))

lemma ToEuler.start_lt (he : m.ToEuler z L) (hz : m.Running z) : z.v < L := by
  simpa only [flow_zero] using he.v_lt hz 0

lemma ToEuler.flow (he : m.ToEuler z L) (hz : m.Valid z) (t : ℝ) :
    m.ToEuler (m.flow z t) L :=
  (Tendsto.comp he (tendsto_atTop_add_const_left _ t tendsto_id)).congr (hz.flow_add t)

lemma ToEuler.interior (he : m.ToEuler z L) (hm : m.Pos) :
    ∀ᶠ t in atTop, m.Interior (m.flow z t) :=
  Tendsto.eventually he (m.isOpen_interior.mem_nhds (hm.interior_euler L))

lemma x'_euler (m : Wedge) (D : Wall) (L : ℝ) :
    m.x' D 1 (m.euler L) = m.bStar * (L * cos (m.theta D)) := by
  rw [x', theta_euler, ang_theta, v_euler, n_euler, mul_zero, zero_div, sub_zero, div_one]

lemma ToEuler.velocity (he : m.ToEuler z L) (hz : m.Valid z) (D : Wall) :
    Tendsto (fun t => m.x' D 1 (m.flow z t)) atTop
      (𝓝 (m.bStar * (L * cos (m.theta D)))) := by
  have hi := hz.pos.interior_euler L
  have ha := (he.valid hz).analyticAt_x' zero_lt_one (hi.not_contact D.other)
  have ht := (fix_left (fix_left ha)).continuousAt.tendsto.comp he
  rw [← x'_euler]
  exact ht

lemma X'_unit (m : Wedge) (D : Wall) (z : State) (t : ℝ) :
    m.X' D 1 z t = m.x' D 1 (m.flow z t) / m.R z t := by
  rw [X', mul_comm 1, x'_mul]

lemma ToEuler.escape (he : m.ToEuler z 1) (hz : m.Valid z) (D : Wall) : m.Escape D z := by
  have hp := mul_pos hz.pos.bStar_pos (mul_pos zero_lt_one (hz.pos.cos_theta_pos D))
  obtain ⟨s, hs⟩ := eventually_atTop.1 <|
    (he.interior hz.pos).and ((he.velocity hz D).eventually (lt_mem_nhds hp))
  refine ⟨s, fun _ ht => (hs _ ht.le).1.not_contact _, fun t ht => ?_⟩
  rw [X'_unit]
  exact (div_pos (hs t ht.le).2 (m.R_pos ..)).le

lemma ToEuler.not_hyper (he : m.ToEuler z L) (hz : m.Valid z) (D : Wall) :
    ¬ m.Hyper D z :=
  fun hh => (tailSpec.binary hz hh.escape hh.sq zero_lt_one).contacts
    ((he.interior hz.pos).mono fun _ hi => hi.not_contact D)

lemma ToEuler.only_plus (he : m.ToEuler z L) (hz : m.Valid z)
    (hd : m.Escape D z) : L = 1 := by
  have hp : 0 ≤ m.bStar * (L * cos (m.theta D)) := by
    obtain ⟨s, hd⟩ := hd
    refine ge_of_tendsto (he.velocity hz D) ?_
    filter_upwards [eventually_gt_atTop s] with t ht
    have h := hd.nonneg t ht
    rwa [X'_unit, le_div_iff₀ (m.R_pos ..), zero_mul] at h
  est [hp, hz.pos.bStar_pos, hz.pos.cos_theta_pos D, he.sq hz]

lemma Valid.escape_R (hz : m.Valid z) (he : m.Escape D z) : Tendsto (m.R z) atTop atTop := by
  have ht : Tendsto (m.X D 1 z) atTop atTop := hz.track.tendsto_X he
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (b ^ 2))] with t h
  have hx : m.X D 1 z t ≤ (1 * m.R z t) ^ 2 := hz.track.X_le D t
  est [h, hx, m.R_pos z t]

lemma ToEuler.R (he : m.ToEuler z 1) (hz : m.Valid z) : Tendsto (m.R z) atTop atTop :=
  hz.escape_R (he.escape hz .A)

lemma Valid.side_exists (hz : m.Valid z) (hq : z.q = 0) (hv : 1 < z.v) :
    ∃ D, m.ang D z.theta < m.theta D := by
  rcases lt_trichotomy z.theta (m.theta .A) with h | h | h
  · exact ⟨.A, h⟩
  · exact absurd (hz.energy_euler hq h) (by est [hv])
  · refine ⟨Wall.A.other, ?_⟩
    rw [ang_other, theta_other]
    exact sub_lt_sub_left h _

lemma Valid.hyper_of_growth (hz : m.Valid z) (hq : z.q = 0)
    (hv : Tendsto (fun t => (m.flow z t).v) atTop atTop) :
    ∃ D, m.Hyper D z := by
  obtain ⟨t, ht⟩ := (hv.eventually (eventually_gt_atTop 1)).exists
  have h := hz.flow t
  have hq := hz.q_flow_zero hq t
  obtain ⟨D, hs⟩ := h.side_exists hq ht
  exact ⟨D, (hz.hyper_flow D t).mp (h.zero_exit hq ht.le hs).1⟩

lemma Auxiliary.wall_cases (D F : Wall) : F = D ∨ F = D.other := by
  cases D <;> cases F <;> decide

lemma Valid.plus_of_escape (hz : m.Valid z) (hq : z.q = 0)
    (he : m.Escape D z) (hn : ¬ m.Hyper D z) :
    m.ToEuler z 1 := by
  rcases hz.radial_cases hq with hv | ⟨L, hl, -⟩
  · obtain ⟨F, hf⟩ := hz.hyper_of_growth hq hv
    rcases Auxiliary.wall_cases D F with rfl | rfl
    · exact (hn hf).elim
    · exact (tailSpec.not_hyper_other hz he hf).elim
  · obtain rfl := ToEuler.only_plus hl hz he
    exact hl

lemma Valid.euler_of_no_contact (hz : m.Valid z) (hq : z.q = 0)
    (hi : ∀ᶠ t in atTop, m.Interior (m.flow z t)) :
    ∃ L, m.ToEuler z L := by
  rcases hz.radial_cases hq with hv | ⟨L, hl, -⟩
  · obtain ⟨D, hh⟩ := hz.hyper_of_growth hq hv
    exact ((tailSpec.binary hz hh.escape hh.sq zero_lt_one).contacts
      (hi.mono fun _ hi => hi.not_contact D)).elim
  · exact ⟨L, hl⟩

end Wedge
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
