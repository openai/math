module

import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dichotomy

/-!
# Two and three bodies

As in Paper I §2.5 there are no anomalous ends. For a centered binary there is a collision
toward at least one end iff the angular momentum vanishes. We also give the radial
finite-lifetime certificate for Paper IV.

* With ≤3 bodies, if an anomaly occurred then ultimately the closest pair would be
  fixed. More precisely it suffices to find a fixed pair at distance ≤1 while total
  diameter is large. It can't reach distance 1 since that would have to be the closest
  distance. Thus the pair and its complement are clusters of bounded diameter, with
  internal forces irrelevant to their centers' accelerations. This contradicts
  superlinear separation.
* For a centered binary, angular momentum precludes collision by the energy identity.
  If it vanishes, use the radial concavity (slope would be identically zero if both ends
  global).
* In that case, lifetime is less than a horizon iff there's a rational time before the
  lifetime and horizon such that even linear extrapolation of the radius predicts a
  negative radius by the horizon. For the "only if", use vanishing of radius at the
  lifetime and the tangent inequality between a sufficiently late time and time zero.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Set Filter Topology

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι} {s : Side} {z : Phase ι d}

/-! ## Auxiliary estimates -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b C : ℝ} {f g : ℝ → E}

lemma change_bound (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) :=
  norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hg t (Ico_subset_Icc_self ht)) _ (right_mem_Icc.mpr hab)

/-- A derivative bound with inverse-square decay. -/
lemma impulse_bound (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    {L : ℝ} (hL : 0 < L + a) (hC : 0 ≤ C)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ C / (L + t) ^ 2) :
    ‖f b - f a‖ ≤ C / (L + a) := by
  let B (t) := C / (L + a) - C / (L + t)
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt B (C / (L + t) ^ 2) t := by
    have hp := (hL.trans_le (add_le_add_right ht.1 _)).ne'
    have h := ((hasDerivAt_const t C).div ((hasDerivAt_id' t).const_add L) hp).const_sub
      (C / (L + a))
    rw [zero_mul, mul_one, zero_sub, neg_div, neg_neg] at h
    exact h
  have hf' (t) (ht : t ∈ Icc a b) := (hf t ht).sub_const (f a)
  have hb : B b ≤ C / (L + a) :=
    sub_le_self _ (div_nonneg hC (hL.le.trans (add_le_add_right hab _)))
  exact (image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [B])
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hg t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hab)).trans hb

end

lemma tail_segment {T : ENNReal} {P : ℝ → Prop} (h : ∀ᶠ t in endFilter T, P t) :
    ∃ a, P a ∧ ∀ᶠ b in endFilter T, a ≤ b ∧ ∀ t ∈ Icc a b, P t := by
  unfold endFilter at *
  split
  · rename_i he
    rw [ite_eq_left he] at h
    obtain ⟨a, ha⟩ := eventually_atTop.mp h
    exact ⟨a, ha a le_rfl, (eventually_ge_atTop a).mono fun _ hb =>
      ⟨hb, fun t ht => ha t ht.1⟩⟩
  · rename_i he
    rw [ite_eq_right he] at h
    obtain ⟨x, hx, hx'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
    obtain ⟨a, ha, ha'⟩ := exists_between (mem_Iio.mp hx)
    exact ⟨a, hx' ⟨ha, ha'⟩, (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha')).mono fun _ hb =>
      ⟨hb.1.le, fun t ht => hx' ⟨ha.trans_le ht.1, ht.2.trans_lt hb.2⟩⟩⟩

/-! ## Ultimately fixed closest pair -/

section

variable [DecidableEq ι] {A : Finset ι} {q : Config ι d}

private lemma gap {t : ℝ} (hD : 2 * (t + 2) ≤ diameter q)
    (hA : cDiam A q ≤ 1) (hB : cDiam Aᶜ q ≤ 1) :
    ∀ i ∈ A, ∀ j ∉ A, 1 + t ≤ ‖q i - q j‖ := by
  intro i hi j hj
  let r := ‖q i - q j‖ + 1
  have h (k) : ‖q i - q k‖ ≤ r := by
    by_cases hk : k ∈ A
    · exact le_add_of_nonneg_of_le (norm_nonneg _) ((norm_sub_le_cDiam q hi hk).trans hA)
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (q j) _).trans (add_le_add le_rfl
        ((norm_sub_le_cDiam q (Finset.mem_compl.mpr hj) (Finset.mem_compl.mpr hk)).trans hB))
  have h' : diameter q ≤ r + r :=
    diameter_le q (by unfold r; positivity) fun k l =>
      (norm_sub_le_norm_sub_add_norm_sub _ (q i) _).trans
        (add_le_add ((norm_sub_rev _ _).trans_le (h k)) (h l))
  unfold r at h'
  linear_combination (hD + h') / 2

omit [Fintype ι] [DecidableEq ι] in
private lemma tiny (h : A.card ≤ 1) : cDiam A q ≤ 1 := by
  refine cDiam_le _ zero_le_one (fun i hi j hj => ?_)
  rw [Finset.card_le_one.mp h i hi j hj, sub_self, norm_zero]
  exact zero_le_one

private lemma strict [Nontrivial ι] (ha : A.card = 2) (hb : Aᶜ.card ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hD : 2 * (t + 2) ≤ diameter q)
    (hm : minSep q < 1) (h : cDiam A q ≤ 1) :
    cDiam A q < 1 := by
  obtain ⟨i, j, hij, he⟩ := exists_minSep q
  rw [he] at hm
  have g := gap hD h (tiny hb)
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · have hf : ({i, j} : Finset ι) = A :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
        (ha.trans (Finset.card_pair hij).symm).le
    rwa [← hf, cDiam_pair]
  · exact (hm.not_ge ((le_add_of_nonneg_right ht).trans (g i hi j hj))).elim
  · rw [norm_sub_rev] at hm
    exact (hm.not_ge ((le_add_of_nonneg_right ht).trans (g j hj i hi))).elim
  · exact (hij (Finset.card_le_one.mp hb i (Finset.mem_compl.mpr hi)
      j (Finset.mem_compl.mpr hj))).elim

end

private lemma growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f v w : ℝ → E}
    {T : ENNReal} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ t in endFilter T, 0 < t ∧ HasDerivAt f (v t) t ∧ HasDerivAt v (w t) t ∧
      ‖w t‖ ≤ C / (1 + t) ^ 2) :
    ∃ B : ℝ, ∀ᶠ t in endFilter T, ‖f t‖ + 1 ≤ B * t := by
  obtain ⟨a, ⟨ha, _⟩, he⟩ := tail_segment h
  let V := C / (1 + a) + ‖v a‖
  have hV : 0 ≤ V := by unfold V; positivity
  use V + (‖f a‖ + 1) / a
  filter_upwards [he] with b hb
  obtain ⟨hab, hb⟩ := hb
  have hv (t) (ht : t ∈ Icc a b) : ‖v t‖ ≤ V := by
    have hd := impulse_bound ht.1
      (fun x hx => (hb x ⟨hx.1, hx.2.trans ht.2⟩).2.2.1)
      (add_pos zero_lt_one ha) hC (fun x hx => (hb x ⟨hx.1, hx.2.trans ht.2⟩).2.2.2)
    exact (norm_le_norm_sub_add _ (v a)).trans (add_le_add hd le_rfl)
  have hd := change_bound hab (fun x hx => (hb x hx).2.1) hv
  rw [add_mul]
  calc
    _ ≤ ‖f b - f a‖ + ‖f a‖ + 1 := add_le_add (norm_le_norm_sub_add ..) le_rfl
    _ = ‖f b - f a‖ + ((‖f a‖ + 1) / a) * a := by rw [div_mul_cancel₀ _ ha.ne', add_assoc]
    _ ≤ _ := add_le_add (hd.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ha.le) hV))
      (mul_le_mul_of_nonneg_left hab (by positivity))

namespace Pos

variable (hm : m.Pos)
include hm

section

private noncomputable def qp (m : Mass ι) (s : Side) (z : Phase ι d) (t : ℝ) :=
  ((m.vf d).flow (s.time t) z).1

local notation "q" => qp m s z
local notation "F" => VF.endFilter (vf m d) s z

private lemma growth_cluster [DecidableEq ι] (hz : z ∈ ordinary)
    (hd : ∀ᶠ t in F, 2 * (t + 2) ≤ diameter (q t))
    {A : Finset ι} (ha : ∀ᶠ t in F, cDiam A (q t) ≤ 1)
    (hb : ∀ᶠ t in F, cDiam Aᶜ (q t) ≤ 1) :
    ∃ B : ℝ, ∀ᶠ t in F, ∀ i ∈ A, ‖q t i‖ ≤ B * t := by
  have hg : ∃ B : ℝ, ∀ᶠ t in F, ‖m.center A (q t)‖ + 1 ≤ B * t := by
    refine growth (v := fun t => m.center A (s.time 1 • ((m.vf d).flow (s.time t) z).2))
      (w := fun t => m.center A (m.accel (q t))) (C := m.total) (hm.weight_nonneg _) ?_
    filter_upwards [hd, ha, hb, (m.vf d).eventually_time_mem_times s hz] with t hd ha hb ht
    exact ⟨ht.1, (m.center A).hasFDerivAt.comp_hasDerivAt t
        (deriv_on_side (m.hasDerivAt_flow_fst ht.2)),
      (m.center A).hasFDerivAt.comp_hasDerivAt t
        (deriv_on_side_again (m.hasDerivAt_flow_snd ht.2)),
      hm.norm_center_accel_le (add_pos zero_lt_one ht.1) (gap hd ha hb)⟩
  obtain ⟨B, hB⟩ := hg
  use B
  filter_upwards [ha, hB] with t ha hB i hi
  exact (norm_le_norm_sub_add _ (m.center A (q t))).trans <|
    (add_le_add ((hm.norm_rel_le hi (q t)).trans ha) le_rfl).trans ((add_comm ..).trans_le hB)

omit hm in
private lemma closest [Nontrivial ι] [DecidableEq ι] (hz : z ∈ ordinary)
    (hd : ∀ᶠ t in F, 2 * (t + 2) ≤ diameter (q t))
    (hs : ∀ᶠ t in F, minSep (q t) < 1) (h : Fintype.card ι ≤ 3) :
    ∃ A : Finset ι, Aᶜ.card ≤ 1 ∧ ∀ᶠ t in F, cDiam A (q t) ≤ 1 := by
  obtain ⟨a, ⟨hs, _⟩, he⟩ :=
    tail_segment (hs.and (hd.and ((m.vf d).eventually_time_mem_times s hz)))
  obtain ⟨i, j, hij, hij'⟩ := exists_minSep (q a)
  let A := ({i, j} : Finset ι)
  have ha : A.card = 2 := Finset.card_pair hij
  have hb : Aᶜ.card ≤ 1 := by rw [Finset.card_compl, ha]; omega
  have hstart : cDiam A (q a) ≤ 1 := by rw [cDiam_pair, ← hij']; exact hs.le
  refine ⟨A, hb, ?_⟩
  filter_upwards [he] with b he
  have hc : ContinuousOn (fun t => cDiam A (q t)) (Icc a b) :=
    fun t ht => ((continuous_cDiam _).continuousAt.comp
      (deriv_on_side (m.hasDerivAt_flow_fst (he.2 t ht).2.2.2)).continuousAt).continuousWithinAt
  by_contra! hf
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc he.1 hc ⟨hstart, hf.le⟩
  obtain ⟨hmin, hdiam, hpos, _⟩ := he.2 t ht
  exact (strict ha hb hpos.le hdiam hmin heq.le).ne heq

theorem not_anomalous [Nontrivial ι] (h : Fintype.card ι ≤ 3) : ¬m.Anomalous s z := by
  intro he
  classical
  have hev := (m.vf d).eventually_time_mem_times s he.mem
  have hd : ∀ᶠ t in F, 2 * (t + 2) ≤ diameter (q t) := by
    filter_upwards [he.tendsto_diameter.eventually (eventually_ge_atTop 8),
      he.tendsto_diameter_div.eventually (eventually_ge_atTop 4), hev] with t h₁ h₂ ht
    have h₂ := (le_div_iff₀ ht.1).mp h₂
    unfold qp
    linear_combination h₁ / 2 + h₂ / 2
  obtain ⟨A, hb, ha⟩ := closest he.mem hd
    ((he.tendsto_minSep hm).eventually (gt_mem_nhds zero_lt_one)) h
  have hb' : ∀ᶠ t in F, cDiam Aᶜ (q t) ≤ 1 := .of_forall fun _ => tiny hb
  obtain ⟨B, hB⟩ := hm.growth_cluster he.mem hd ha hb'
  obtain ⟨C, hC⟩ := hm.growth_cluster he.mem hd hb' (by rwa [compl_compl])
  obtain ⟨t, ht, hB, hC, hD⟩ := (hev.and (hB.and (hC.and
    (he.tendsto_diameter_div.eventually (eventually_gt_atTop (2 * max B C)))))).exists
  have H (i) : ‖q t i‖ ≤ max B C * t := by
    by_cases hi : i ∈ A
    · exact (hB i hi).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht.1.le)
    · exact (hC i (Finset.mem_compl.mpr hi)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) ht.1.le)
  apply hD.not_ge
  rw [div_le_iff₀ ht.1, mul_assoc, two_mul]
  obtain ⟨i, j, hij⟩ := exists_diameter (q t)
  exact hij.trans_le ((norm_sub_le ..).trans (add_le_add (H i) (H j)))

end

theorem normal_or_collision [Nontrivial ι] (h : Fintype.card ι ≤ 3)
    (hz : z ∈ ordinary) (s : Side) :
    m.Normal s z ∨ m.Collision s z := by
  rcases hm.alternatives hz s with hn | hs | he | hc
  · exact .inl hn
  · exact (hm.not_anomalous h (.inl hs)).elim
  · exact (hm.not_anomalous h (.inr he)).elim
  · exact .inr hc

/-! ## Centered binary identities -/

section

open scoped RealInnerProductSpace

variable (h : Fintype.card ι = 2) {i j : ι}
include h

omit hm in
private lemma pair_all [DecidableEq ι] (hij : i ≠ j) :
    ({i, j} : Finset ι) = Finset.univ :=
  Finset.eq_univ_of_card _ ((Finset.card_pair hij).trans h.symm)

/-- Two-body form: relative term (with reduced mass) plus center-of-mass term. -/
lemma form_binary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hij : i ≠ j) (B : V d →L[ℝ] V d →L[ℝ] E) (x y : Config ι d) :
    m.form B x y =
      (m i * m j / (m i + m j)) • B (x j - x i) (y j - y i) +
      m.total • B (m.cm x) (m.cm y) := by
  classical
  conv_lhs => rw [← inMass_univ m, hm.covariance]
  have single (i : ι) :
      (m.inMass {i}).form B (m.rel {i} x) (m.rel {i} y) = 0 := by
    rw [inMass_form, Finset.sum_singleton, rel_apply m _ y, hm.center_singleton, sub_self,
      map_zero, smul_zero]
  congr 1
  rw [← pair_all h hij, ← Finset.singleton_union,
      hm.form_rel_union B (Finset.disjoint_singleton.mpr hij)]
  simp only [single, weight_singleton, hm.center_singleton, zero_add]

omit hm in
lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Mass.U_binary (m : Mass ι) (hij : i ≠ j) (q :
    Config ι d) :
    m.U q = m i * m j / ‖q j - q i‖ := by
  classical
  rw [← cU_univ, ← pair_all h hij, m.cU_pair hij]

lemma pairing_binary (hij : i ≠ j) (x y : Config ι d) (hy : m.cm y = 0) :
    m.pairing x y = m i * m j / (m i + m j) * ⟪x j - x i, y j - y i⟫ := by
  rw [pairing, hm.form_binary h hij, hy, map_zero, smul_zero, add_zero]
  rfl

lemma inertia_binary (hij : i ≠ j) (x : Config ι d) (hx : m.cm x = 0) :
    m.inertia x = m i * m j / (m i + m j) * ‖x j - x i‖ ^ 2 := by
  rw [inertia, hm.pairing_binary h hij x x hx, real_inner_self_eq_norm_sq]

lemma J_binary (hij : i ≠ j) (z : Phase ι d) (hv : m.cm z.2 = 0) :
    m.J z = (m i * m j / (m i + m j)) • wedge (z.1 j - z.1 i) (z.2 j - z.2 i) := by
  rw [J, hm.form_binary h hij, hv, map_zero, smul_zero, add_zero]

omit hm in
private lemma binary_nontrivial : Nontrivial ι :=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [h]; decide)

lemma binary_identity (hc : m.com z = 0) :
    m.pairing z.1 z.2 ^ 2 + ‖m.J z‖ ^ 2 = m.inertia z.1 * (2 * m.K z.2) := by
  have := binary_nontrivial h
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨hx, hy⟩ := hm.com_eq_zero.mp hc
  rw [hm.pairing_binary h hij _ _ hy, hm.J_binary h hij _ hy, two_mul_K,
    hm.inertia_binary h hij _ hx, hm.inertia_binary h hij _ hy,
    norm_smul, mul_pow, mul_pow, norm_wedge_sq, Real.norm_eq_abs, sq_abs]
  rw [← mul_add, add_sub_cancel, sq (m i * m j / _), mul_mul_mul_comm]

end

private lemma binary_zero (h : Fintype.card ι = 2) (hc : m.com z = 0)
    (he : m.Collision s z) :
    Tendsto (fun t => m.radius ((m.vf d).flow (s.time t) z).1)
      ((m.vf d).endFilter s z) (𝓝 0) ∧ m.J z = 0 := by
  have := binary_nontrivial h
  obtain ⟨x, hx, hp⟩ := he.2.2
  rw [mem_regularConfig] at hx
  push Not at hx
  obtain ⟨i, j, hij, heq⟩ := hx
  let y (t : ℝ) := (m.vf d).flow (s.time t) z
  let r (t : ℝ) := ‖(y t).1 j - (y t).1 i‖
  have hr : Tendsto r ((m.vf d).endFilter s z) (𝓝 0) := by
    have h' := (((continuous_apply j).tendsto x).comp hp).sub
      (((continuous_apply i).tendsto x).comp hp)
    simpa only [heq, sub_self, norm_zero] using! h'.norm
  let μ := m i * m j / (m i + m j)
  have hyc (t) : m.com (y t) = 0 := m.com_flow_zero hc _
  have hi (t) : m.inertia (y t).1 = μ * r t ^ 2 :=
    hm.inertia_binary h hij _ (hm.com_eq_zero.mp (hyc t)).1
  have hi' : Tendsto (fun t => m.inertia (y t).1) ((m.vf d).endFilter s z) (𝓝 0) := by
    simpa only [hi, sq, zero_mul, mul_zero] using (hr.pow 2).const_mul μ
  refine ⟨?_, ?_⟩
  · simpa only [radius, Real.sqrt_zero] using hi'.sqrt
  have hiu (t) : m.inertia (y t).1 * m.U (y t).1 = μ * (r t * (m i * m j)) := by
    rw [hi, m.U_binary h hij]
    change μ * r t ^ 2 * (_ / r t) = _
    by_cases ht : r t = 0
    · rw [ht, div_zero, mul_zero, zero_mul, mul_zero]
    rw [sq, mul_assoc, mul_assoc, mul_div_cancel₀ _ ht]
  have hk : Tendsto (fun t => m.inertia (y t).1 * (2 * m.K (y t).2))
      ((m.vf d).endFilter s z) (𝓝 0) := by
    have hh (t) : m.H (y t) = m.H z := m.H_flow _ _
    simp only [m.K_eq_H_add_U (y _), hh, mul_left_comm _ (2 : ℝ), mul_add, hiu]
    simpa using ((hi'.mul_const (m.H z)).const_mul 2).add
      (((hr.mul_const (m i * m j)).const_mul μ).const_mul 2)
  suffices ‖m.J z‖ ^ 2 ≤ 0 from
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))
  refine ge_of_tendsto hk (.of_forall fun t => ?_)
  rw [← hm.binary_identity h (hyc t)]
  have he : m.J (y t) = m.J z := m.J_flow _ _
  rw [he]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem binary_normal (h : Fintype.card ι = 2) (hz : z ∈ ordinary)
    (hc : m.com z = 0) (hj : m.J z ≠ 0) (s : Side) :
    m.Normal s z := by
  have := binary_nontrivial h
  exact (hm.normal_or_collision (by rw [h]; decide) hz s).resolve_right
    (fun he => hj (hm.binary_zero h hc he).2)

section

variable (h : Fintype.card ι = 2) (hc : m.com z = 0) (hj : m.J z = 0)
include h hc hj

private lemma radial_kinetic (hz : z ∈ ordinary) :
    m.radSpeed z ^ 2 = 2 * m.K z.2 := by
  have := binary_nontrivial h
  have hid := hm.binary_identity h hc
  rw [hj, norm_zero, sq (0 : ℝ), zero_mul, add_zero, ← hm.radius_sq] at hid
  rw [radSpeed, div_pow, hid,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (hm.radius_pos_of_mem hz).ne')]

local notation "x" => (fun t => VF.flow (vf m d) t z)

private lemma radial_accel {t : ℝ} (ht : t ∈ (m.vf d).times z) :
    HasDerivAt (fun t => m.radSpeed (x t)) (-(m.U (x t).1 / m.radius (x t).1)) t := by
  have := binary_nontrivial h
  have hd := hm.hasDerivAt_radSpeed ht
  rw [hm.radial_kinetic h (m.com_flow_zero hc t) ((m.J_flow t z).trans hj) (m.flow_ordinary ht),
    two_mul, add_sub_add_left_eq_sub, m.K_eq_H_add_U (x t), H_flow, ← sub_sub,
    sub_self, zero_sub, neg_div] at hd
  exact hd

private lemma radial_tangent {t u : ℝ}
    (ht : t ∈ (m.vf d).times z) (hu : u ∈ (m.vf d).times z) :
    m.radius (x u).1 ≤ m.radius (x t).1 + m.radSpeed (x t) * (u - t) := by
  have := binary_nontrivial h
  have cv : ConvexOn ℝ ((m.vf d).times z) (fun t => -(m.radius (x t).1)) :=
    convex_of_derivs ((m.vf d).ordConnected_times z).convex
      (fun _ ht => (hm.hasDerivAt_radius ht).neg)
      (fun _ ht => (hm.radial_accel h hc hj ht).neg)
      (fun t _ => neg_nonneg.mpr (neg_nonpos.mpr (div_nonneg (hm.U_nonneg _) (m.radius_nonneg _))))
  have he := convex_tangent cv ht hu (hm.hasDerivAt_radius ht).neg
  rw [neg_mul, sub_neg_eq_add, neg_le] at he
  rw [neg_add, neg_neg, ← sub_eq_add_neg] at he
  exact sub_le_iff_le_add'.mp he

private lemma radial_tangent_side {t u : ℝ}
    (ht : s.time t ∈ (m.vf d).times z) (hu : s.time u ∈ (m.vf d).times z) :
    m.radius (x (s.time u)).1 ≤
      m.radius (x (s.time t)).1 + (u - t) * s.time (m.radSpeed (x (s.time t))) := by
  rw [mul_comm]
  have he := hm.radial_tangent h hc hj ht hu
  rw [← s.time_sub] at he
  cases s
  · exact he
  · simpa only [Side.time_past, neg_mul, mul_neg] using he

end

theorem binary_collision (h : Fintype.card ι = 2) (hz : z ∈ ordinary)
    (hc : m.com z = 0) (hj : m.J z = 0) :
    ∃ s, m.Collision s z := by
  have := binary_nontrivial h
  by_contra hf
  have hl (s) := ((hm.normal_or_collision (by rw [h]; decide) hz s).resolve_right
    (fun he => hf ⟨s, he⟩)).2.1
  have ht (t) : t ∈ (m.vf d).times z := by
    rw [VF.mem_times_iff, VF.Tplus, VF.Tminus, hl, hl]
    exact ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  -- An everywhere-positive function on the whole real line with this tangent
  -- inequality would have zero slope everywhere.
  have he : (fun t => m.radSpeed ((m.vf d).flow t z)) = fun _ => 0 := by
    funext t
    by_contra hne
    let x := (m.vf d).flow t z
    let u := -(m.radius x.1) / m.radSpeed x + t
    have hpos := hm.radius_pos_of_mem (m.flow_ordinary (ht u))
    apply (hpos.trans_le (hm.radial_tangent h hc hj (ht t) (ht u))).ne'
    rw [show u - t = -(m.radius x.1) / m.radSpeed x from add_sub_cancel_right ..]
    change m.radius x.1 + m.radSpeed x * (-(m.radius x.1) / m.radSpeed x) = 0
    rw [mul_div_cancel₀ _ hne, add_neg_cancel]
  have hd := hm.radial_accel h hc hj (ht 0)
  rw [he] at hd
  simp only [VF.flow_zero] at hd
  exact (neg_neg_of_pos (div_pos (hm.U_pos hz) (hm.radius_pos_of_mem hz))).ne
    (hd.unique (hasDerivAt_const ..))

/-! ## Finite lifetime test from the radial tangent -/

omit hm in
private lemma certificate {T : ENNReal} {P : ℝ → Prop} {r v : ℝ → ℝ}
    (hT : 0 < T) (hex : ∀ t, 0 ≤ t → ENNReal.ofReal t < T → P t)
    (hp : ∀ t, P t → 0 < r t)
    (hl : T ≠ ⊤ → Tendsto r (endFilter T) (𝓝 0))
    (h : ∀ t u, P t → P u → r u ≤ r t + (u - t) * v t) (a : ℝ) :
    T < ENNReal.ofReal a ↔
      ∃ t : ℚ, (0 : ℝ) < t ∧ (t : ℝ) < a ∧ P t ∧ r t + (a - t) * v t < 0 := by
  constructor
  · intro ha
    have hne := (ha.trans ENNReal.ofReal_lt_top).ne
    have hTa := (ENNReal.lt_ofReal_iff_toReal_lt hne).mp ha
    have hz := hex 0 le_rfl (by rwa [ENNReal.ofReal_zero])
    have ht : Tendsto id (endFilter T) (𝓝 T.toReal) := by
      rw [endFilter_of_ne_top hne]
      exact tendsto_id.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in endFilter T, a * r t < (a - t) * r 0 :=
      ((hl hne).const_mul a).eventually_lt ((ht.const_sub a).mul_const (r 0))
        (by rw [mul_zero]; exact mul_pos (sub_pos.mpr hTa) (hp _ hz))
    have he := (eventually_pos_endFilter hT).and hev
    rw [endFilter_of_ne_top hne] at he
    obtain ⟨b, hb, hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
    obtain ⟨t, ht₁, ht₂⟩ := exists_rat_btwn (mem_Iio.mp hb)
    obtain ⟨⟨ht, ht'⟩, hlt⟩ := hb' ⟨ht₁, ht₂⟩
    have hpt := hex _ ht.le ht'
    have hta := ht₂.trans hTa
    refine ⟨t, ht, hta, hpt, (mul_lt_mul_iff_right₀ ht).mp ?_⟩
    linear_combination hlt + mul_le_mul_of_nonneg_left (h _ _ hpt hz) (sub_nonneg.mpr hta.le)
  · rintro ⟨t, ht, hta, hpt, hlt⟩
    by_contra! ha
    -- If we lasted up to a, the tangent evaluated at a couldn't be negative
    have he : ∀ᶠ u in 𝓝[<] a, 0 ≤ r t + (u - t) * v t := by
      have ha₀ := ht.trans hta
      filter_upwards [Ioo_mem_nhdsLT ha₀] with u hu
      have hpu := hex u hu.1.le (((ENNReal.ofReal_lt_ofReal_iff ha₀).mpr hu.2).trans_le ha)
      exact (hp _ hpu).le.trans (h _ _ hpt hpu)
    exact hlt.not_ge (ge_of_tendsto
      ((((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _).mul_const _).const_add _) he)

theorem binary_life_lt (h : Fintype.card ι = 2) (hz : z ∈ ordinary)
    (hc : m.com z = 0) (hj : m.J z = 0) (s : Side) (a : ℝ) :
    (m.vf d).life s z < ENNReal.ofReal a ↔ ∃ t : ℚ, (0 : ℝ) < t ∧ (t : ℝ) < a ∧
      s.time t ∈ (m.vf d).times z ∧
      let x := (m.vf d).flow (s.time t) z
      m.inertia x.1 + (a - t) * s.time (m.pairing x.1 x.2) < 0 := by
  have := binary_nontrivial h
  let y (t : ℝ) := (m.vf d).flow (s.time t) z
  let P (t) := s.time t ∈ (m.vf d).times z
  have hp (t) (ht : P t) : 0 < m.radius (y t).1 :=
    hm.radius_pos_of_mem (m.flow_ordinary ht)
  have hl (he : (m.vf d).life s z ≠ ⊤) :=
    (hm.binary_zero h hc
      ((hm.normal_or_collision (by rw [h]; decide) hz s).resolve_left (fun hn => he hn.2.1))).1
  refine (certificate (v := fun t => s.time (m.radSpeed (y t)))
    ((m.vf d).life_pos s hz) (fun t ht => ((m.vf d).time_mem_times s ht).mpr) hp hl
    (fun _ _ => hm.radial_tangent_side h hc hj) a).trans ?_
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun ht => ?_
  let x := y t
  have hmul : s.time (m.pairing x.1 x.2) = s.time (m.radSpeed x) * m.radius x.1 := by
    rw [radSpeed]
    have hs (x y : ℝ) : s.time x * y = s.time (x * y) := by cases s <;> simp
    rw [hs, div_mul_cancel₀ _ (hp t ht).ne']
  change m.radius x.1 + (a - t) * s.time (m.radSpeed x) < 0 ↔
    m.inertia x.1 + (a - t) * s.time (m.pairing x.1 x.2) < 0
  rw [hmul, ← hm.radius_sq, sq, ← mul_assoc, ← add_mul]
  rw [← mul_lt_mul_iff_left₀ (show 0 < m.radius x.1 from hp _ ht), zero_mul]

end Pos
end OAI.MathematicalPhysics.NewtonianGravity.Mass
