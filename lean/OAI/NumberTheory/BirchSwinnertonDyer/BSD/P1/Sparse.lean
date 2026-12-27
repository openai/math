module

public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


/-- The density estimate (finite tests also encode local finiteness). -/
structure LogSparse (m : ℝ → ℕ) (D : ℝ) : Prop where
  pos : 0 < D
  count (u : ℝ) (s : Finset ℝ) : (∀ y ∈ s, y ∈ Set.Icc u (u + 1)) →
    ∑ y ∈ s, (m y : ℝ) ≤ D * Real.log (2 + |u|)

/-- Separation from zero. -/
structure ZeroGap (m : ℝ → ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le (y : ℝ) : m y ≠ 0 → y ≠ 0 → δ ≤ |y|

namespace Interpolation

/-- Polynomial weight. -/
abbrev W (t : ℝ) := 2 + |t|

open Filter Real

lemma W_pos (t : ℝ) : 0 < W t := by positivity
lemma one_le_W (t : ℝ) : 1 ≤ W t := by unfold W; linarith [abs_nonneg t]

lemma W_add (s t : ℝ) : W (s+t) ≤ W s * W t := by
  unfold W
  nlinarith [abs_add_le s t, abs_nonneg s, abs_nonneg t]

lemma W_close {s t : ℝ} (h : |s-t| ≤ 2) : W s ≤ 2 * W t := by
  unfold W
  linarith [abs_sub_abs_le_abs_sub s t, abs_nonneg t]

lemma W_sq (t : ℝ) : W t ^ 2 ≤ 8 * (1 + t^2) := by
  unfold W
  nlinarith [sq_abs t, sq_nonneg (2-|t|)]

lemma log_W_lower (t : ℝ) : 1/2 ≤ log (W t) := by
  refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ)<2) (by simp [W]))
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

lemma log_W_pos (t : ℝ) : 0 < log (W t) :=
  lt_of_lt_of_le (by norm_num) (log_W_lower t)

lemma log_W_add (s t : ℝ) : log (W (s+t)) ≤ 4 * log (W s) * log (W t) := by
  refine (Real.log_le_log (W_pos _) (W_add ..)).trans ?_
  rw [log_mul (W_pos _).ne' (W_pos _).ne']
  nlinarith [log_W_lower s, log_W_lower t]

lemma summable_W_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ => W n ^ (-p)) := by
  refine (Real.summable_abs_int_rpow hp).of_norm_bounded_eventually ?_

  filter_upwards [eventually_cofinite_ne 0] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (by exact_mod_cast hn)) (by simp [W]) (by linarith)

lemma summable_W : Summable (fun n : ℤ => 1 / W n ^ 2) := by
  simpa [Real.rpow_neg (W_pos _).le] using summable_W_rpow (p := 2) (by norm_num)

lemma summable_log_W : Summable (fun n : ℤ => log (W n) / W n ^ 2) := by
  refine ((summable_W_rpow (p := 3/2) (by norm_num)).div_const (1/2)).of_nonneg_of_le
    (fun n => div_nonneg (log_W_pos _).le (by positivity)) (fun n => ?_)
  apply (div_le_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div, ← Real.rpow_two, ← Real.rpow_add (W_pos _),
    show -(3/2:ℝ)+2 = 1/2 by norm_num]
  exact Real.log_le_rpow_div (by positivity) (by norm_num)

end Interpolation

namespace LogSparse

open Real Interpolation

variable {m : ℝ → ℕ} {D : ℝ}

lemma mono (h : LogSparse m D) {k : ℝ → ℕ} (hk : k ≤ m) : LogSparse k D where
  pos := h.pos
  count u s hs := (Finset.sum_le_sum (fun y _ => Nat.cast_le.mpr (hk y))).trans (h.count u s hs)

/-- Absolute constant for the kernel sum. -/
def kernelC : ℝ := 16 * ∑' n : ℤ, log (W n) / W n ^ 2

lemma kernelC_pos : 0 < kernelC :=
  mul_pos (by norm_num) (summable_log_W.tsum_pos
    (fun _ => div_nonneg (log_W_pos _).le (by positivity)) 0
    (div_pos (log_W_pos _) (by positivity)))

lemma sum_kernel (h : LogSparse m D) (t : ℝ) (s : Finset ℝ) :
    ∑ y ∈ s, (m y : ℝ) / W (t-y) ^ 2 ≤ kernelC * D * log (W t) := by
  let g (y : ℝ) := ⌊y-t⌋
  rw [← Finset.sum_fiberwise_of_maps_to (g := g)
    (fun y hy => Finset.mem_image_of_mem g hy)]
  unfold kernelC
  rw [mul_comm 16, mul_assoc, mul_assoc]
  have hD := h.pos
  have ht := log_W_pos t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (summable_log_W.sum_le_tsum (s.image g)
      (fun _ _ => div_nonneg (log_W_pos _).le (by positivity))) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_

  have hw (y : ℝ) (hy : y ∈ s.filter (fun x => g x = n)) :
      y ∈ Set.Icc (t+n) (t+n+1) := by
    rw [← (Finset.mem_filter.mp hy).2]
    unfold g
    constructor <;> linarith [Int.floor_le (y-t), Int.lt_floor_add_one (y-t)]
  calc
    _ ≤ (∑ y ∈ s with g y = n, (m y : ℝ)) * (4 / W n ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy => ?_
      obtain ⟨h₁,h₂⟩ := hw y hy
      have h₃ : W n ≤ 2 * W (y-t) := W_close (abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [show W (t-y) = W (y-t) by simp [W,abs_sub_comm], ← mul_one_div]
      refine mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_) (by positivity)
      nlinarith [pow_le_pow_left₀ (W_pos _).le h₃ 2]
    _ ≤ D * (4 * log (W t) * log (W n)) * (4 / W n ^ 2) :=
      mul_le_mul_of_nonneg_right ((h.count _ _ hw).trans
        (mul_le_mul_of_nonneg_left (log_W_add ..) hD.le)) (by positivity)
    _ = _ := by ring

lemma summable_kernel (h : LogSparse m D) (t : ℝ) :
    Summable (fun y => (m y : ℝ) / W (t-y) ^ 2) :=
  summable_of_sum_le (by intro y; change 0 ≤ _; positivity) (h.sum_kernel t)

lemma tsum_kernel (h : LogSparse m D) (t : ℝ) :
    ∑' y, (m y : ℝ) / W (t-y) ^ 2 ≤ kernelC * D * log (W t) :=
  (h.summable_kernel t).tsum_le_of_sum_le (h.sum_kernel t)

lemma countable (h : LogSparse m D) : {y | m y ≠ 0}.Countable :=
  (h.summable_kernel 0).countable_support.mono fun _ hy =>
    div_ne_zero (Nat.cast_ne_zero.mpr hy) (by positivity)

lemma finite (h : LogSparse m D) (t r : ℝ) : {y | m y ≠ 0 ∧ |t-y| ≤ r}.Finite := by
  have h₁ := (h.summable_kernel t).tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by positivity : 0 < 1 / W r ^ 2))
  refine (Filter.eventually_cofinite.mp h₁).subset fun y hy => not_lt_of_ge ?_
  obtain ⟨hy₁,hy₂⟩ := hy
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy₁
  · exact pow_le_pow_left₀ (W_pos _).le (by unfold W; linarith [le_abs_self r]) 2

lemma exists_zeroGap (h : LogSparse m D) : ∃ δ, ZeroGap m δ := by
  have h₁ := ((h.finite 0 1).sdiff (t := {0})).isClosed.isOpen_compl
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp (h₁.inter (Metric.isOpen_ball (x := 0) (ε := 1)))
    (x := 0) (by simp)
  refine ⟨δ,hδ,fun y hm hy => not_lt.mp fun hy' => ?_⟩
  have he := h (show y ∈ Metric.ball (0:ℝ) δ by simpa)
  exact he.1 ⟨⟨hm, by simpa [Real.dist_eq,abs_sub_comm] using (Metric.mem_ball.mp he.2).le⟩,hy⟩

end LogSparse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
