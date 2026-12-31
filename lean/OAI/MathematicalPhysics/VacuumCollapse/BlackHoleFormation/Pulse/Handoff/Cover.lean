module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Far
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Props

/-!
# Cover geometry

All statements in this file are purely coordinate-geometric. We collect them
so consumers can use the far estimates without knowing how the region is
constructed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter Kerr
open scoped Topology ContDiff

/-- Past zoom scale as function of cylinder point. -/
def p (A : ℝ) (z : V 4) := advanced z - 4 * A

/-- Future zoom scale as function of cylinder point. -/
def q (A : ℝ) (z : V 4) := 4 * A - z 0

lemma p_add_q (A : ℝ) (z : V 4) : p A z + q A z = vShift (x z) := by
  unfold p q advanced
  abel

lemma seam_tendsto (A : ℝ) {z : V 4} (hz : x z = 0) :
    Tendsto (fun y => p A y * x y) (𝓝[{y | 0 < x y}] z) (𝓝 2) := by
  have hx : Tendsto x (𝓝[{y | 0 < x y}] z) (𝓝 0) := hz ▸
    tendsto_nhdsWithin_of_tendsto_nhds continuous_x.continuousAt
  have hq : Continuous (q A) := continuous_const.sub (continuous_apply _)
  have h := (tendsto_mul_vShift.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hx, self_mem_nhdsWithin⟩)).sub
      ((tendsto_nhdsWithin_of_tendsto_nhds hq.continuousAt).mul hx)
  rw [mul_zero, sub_zero] at h
  refine h.congr fun y => ?_
  rw [Function.comp_apply, ← p_add_q A, mul_comm, add_mul, add_sub_cancel_right]

/-- Properties used of the large parameter. -/
structure GoodSize (A : ℝ) : Prop where
  large : 100 ≤ A
  offset : |offset| ≤ 0.1 * A
  far {r : ℝ} : 0 < r → (A ≤ vShift r ∨ A * r < 2) →
    r < 0.2 ∧ vShift r * r ∈ Ioo 1.999 2.001 ∧
    delay r * r ∈ Ioo 1.999 2.001 ∧
    slope r * r ^ 2 ∈ Ioo 1.99 2.01

lemma eventually_goodSize : ∀ᶠ A in atTop, GoodSize A := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0,
      r < 0.2 ∧ r * vShift r ∈ Ioo 1.999 2.001 ∧
      r * delay r ∈ Ioo 1.999 2.001 ∧
      slope r * r ^ 2 ∈ Ioo 1.99 2.01 :=
    ((eventually_lt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds).and
      ((tendsto_mul_vShift.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))).and
      ((tendsto_mul_delay.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))).and
        (tendsto_mul_slope.eventually (Ioo_mem_nhds (by norm_num) (by norm_num)))))
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (|offset| / 0.1),
    eventually_gt_atTop (vShift r), eventually_ge_atTop (2 / r)] with A hA ho hv hd
  refine ⟨hA, (div_le_iff₀' (by norm_num)).mp ho, ?_⟩
  intro s hs h'
  rw [mul_comm (vShift s), mul_comm (delay s)]
  refine h ⟨hs, ?_⟩
  refine lt_of_not_ge fun hrs => ?_
  rcases h' with h' | h'
  · exact (vShift_anti hr hs hrs).not_gt (hv.trans_le h')
  · exact h'.not_ge (((div_le_iff₀ hr).mp hd).trans
      (mul_le_mul_of_nonneg_left hrs (le_trans (by norm_num) hA)))

namespace GoodSize

variable {A : ℝ} (h : GoodSize A) {T : ℝ} {z : V 4}
include h

lemma pos : 0 < A := lt_of_lt_of_le (by norm_num) h.large

lemma q_lb (ht : z 0 < 0.02) : 3.99 * A < q A z := by
  unfold q
  linarith only [ht, h.large]

/-- The region near and beyond the causal seam `p x = 1` is in the future
wing. Last inequality compares time orientation. -/
lemma split (ht : z 0 < 0.02) (hx : 0 < x z)
    (hp : 0.99 ≤ p A z * x z) :
    x z < 0.2 ∧ 3 * A < p A z ∧ q A z * x z < 1.02 ∧
    (q A z) ^ 2 < slope (x z) * (1 + 2 * (q A z * x z)) := by
  have lb := h.q_lb ht
  have hq : 0 < q A z := lt_trans (mul_pos (by norm_num) h.pos) lb
  have hv : A ≤ vShift (x z) := by
    have he : 0 < p A z := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hp) hx.le
    rw [← p_add_q A z]
    linarith only [lb, h.pos, he]
  obtain ⟨hr, hv', _, hs⟩ := h.far hx (.inl hv)
  rw [← p_add_q A z] at hv'
  have ub : q A z * x z < 1.02 := by linarith only [hp, hv'.2]
  refine ⟨hr, ?_, ub, ?_⟩
  · refine lt_of_mul_lt_mul_right ?_ hx.le
    linarith only [mul_lt_mul_of_pos_right lb hx, hp, ub]
  · have hb : (q A z) ^ 2 < slope (x z) := by
      refine lt_of_mul_lt_mul_right ?_ (sq_nonneg (x z))
      rw [← mul_pow]
      exact lt_trans (pow_lt_pow_left₀ ub (mul_pos hq hx).le (by decide))
        (lt_trans (by norm_num) hs.1)
    exact hb.trans_le (le_mul_of_one_le_right
      ((sq_nonneg _).trans hb.le)
      (le_add_of_nonneg_right (mul_pos (by norm_num) (mul_pos hq hx)).le))

lemma future_of_split (hT : T ≤ 0.02) (ht : z 0 < T) (hx : 0 < x z)
    (hp : 0.99 ≤ p A z * x z) : z ∈ skyZone (4 * A) T :=
  ⟨ht, hx, lt_trans (h.split (ht.trans_le hT) hx hp).2.2.1 (by norm_num)⟩

lemma future_props (hT : T ≤ 0.02) (hz : z ∈ skyZone (4 * A) T) :
    x z < 0.2 ∧ 2.3 * A < p A z ∧ 0.79 < p A z * x z := by
  obtain ⟨ht, hx, hq : q A z * x z < _⟩ := hz
  have lb := mul_lt_mul_of_pos_right (h.q_lb (ht.trans_le hT)) hx
  obtain ⟨hr, hv', _⟩ := h.far hx (.inr (by linarith only [hq, lb]))
  rw [← p_add_q A z] at hv'
  have hp : 0.79 < p A z * x z := by linarith only [hv'.1, hq]
  exact ⟨hr, lt_of_mul_lt_mul_right (by linarith only [lb, hq, hp]) hx.le, hp⟩

lemma sky_subset_zone (hT : T ≤ 0.02) :
    skyZone (4 * A) T ⊆ zone T := by
  intro z hz
  obtain ⟨hx, hp, _⟩ := h.future_props hT hz
  unfold p at hp
  exact ⟨hz.1, ⟨hz.2.1, hx.trans (by norm_num)⟩, by linarith only [hp, h.large]⟩

lemma past_small (hz : z ∈ pastZone A T) : x z < 0.2 := by
  have hp : A < z 0 - 4 * A := by linarith only [h.pos, hz.1]
  have ub := (mul_lt_mul_of_pos_right hp hz.2.1).trans hz.2.2.1
  exact (h.far hz.2.1 (.inr (ub.trans (by norm_num)))).1

lemma zone_of_past (a : V 3) (hz : z ∈ pastZone A T) :
    radInv a z ∈ zone T := by
  have hx := h.past_small hz
  have hx' : x z < 2 := hx.trans (by norm_num)
  refine ⟨hz.2.2.2, ?_, ?_⟩
  · rw [x_radInv a hx']
    exact ⟨hz.2.1, hx.trans (by norm_num)⟩
  · rw [advanced, x_radInv a hx', radInv_time, sub_add_cancel]
    exact lt_trans (by linarith only [h.large]) hz.1

end GoodSize

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
