module

public import OAI.Analysis.Langlands.Energy.Edge
public import OAI.Analysis.Langlands.Energy.InBand.BandEdit
import OAI.NumberTheory.Langlands.JumpBasic

/-! Aggregate cost of one clean jump. -/

public section

namespace OAI.Analysis.Langlands.Energy

open NumberTheory.Langlands

open _root_.MeasureTheory Real TimeGroup ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {α : Type*} {label : TimeGroup G → α}
  {u : ℝ} {s : Set (TimeGroup G)}

private lemma step_exp {A B t j : ℝ} (h : A = B ∨ A * exp t = B * exp (t+j)) :
    ∃ r, |r| ≤ |j| / 2 ∧ exp ((t+j)/2) * B = exp r * (exp (t/2) * A) := by
  rcases h with rfl|h
  · exact ⟨j / 2, by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)],
      by rw [← mul_assoc, ← exp_add, add_div, add_comm (t/2)]⟩
  · rw [exp_add] at h
    have hab : A = B * exp j := mul_right_cancel₀ (exp_pos t).ne'
      (h.trans (by ring))
    refine ⟨-(j/2), by rw [abs_neg, abs_div]; norm_num, ?_⟩
    rw [hab, add_div, exp_add, exp_neg]
    rw [show exp j = exp (j/2) * exp (j/2) by rw [← exp_add, add_halves]]
    field_simp

lemma Tidy.signal_step (h : Tidy label u s) (hu : 0 ≤ u) {t x ℓ a f}
    (hf : Piece label t x ℓ a f)
    (hℓ : ℓ ≤ 1) {w} (hw : w ∉ edge label u s t x ℓ) {z} (hz : z ∈ s) :
    (f.signal (w*z) - f.signal w) ^ 2 ≤ exp (-u) * (f.signal w)^2 := by
  have hs : exp (-u) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  obtain ⟨r,hr,he⟩ := step_exp (t := w.1.toAdd) (j := z.1.toAdd)
    (h.edge_step hf hℓ hw hz)
  have hq : f.signal (w*z) = exp r * f.signal w := by
    rw [Profile.signal_apply, Profile.signal_apply]
    exact he
  have hj := h.short z hz
  have hd : |exp r - 1| ≤ exp (-u) :=
    (abs_exp_sub_one_le (by linarith)).trans (by linarith)
  rw [hq, ← sub_one_mul, mul_pow]
  gcongr
  apply (sq_le_sq.mpr (hd.trans (le_abs_self _))).trans
  nlinarith [exp_pos (-u)]


variable {ι : Type*} [Fintype ι]

/-- A disjoint family with a common budget. -/
structure Sheet (label : TimeGroup G → α) (t : Finset ℝ) (x ℓ a n : ℝ)
    (f : ι → Profile G) : Prop where
  ha : 0 ≤ a
  piece : ∀ i, Piece label t x ℓ a (f i)
  disjoint : ∀ i j, i ≠ j → ∀ z, f i z ≠ 0 → f j z = 0
  hℓ : ℓ ≤ 1
  hn : 1 ≤ n
  card : t.card ≤ exp n

variable {t : Finset ℝ} {x ℓ a n : ℝ} {f : ι → Profile G}

namespace Sheet

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [Fintype ι] in
lemma band_one (hf : Sheet label t x ℓ a n f) (i : ι) :
    InBand x 1 a (f i) := (hf.piece i).band.unit hf.hℓ

section
omit [IsTopologicalGroup G] [CompactSpace G]

private lemma sum_sq (hf : Sheet label t x ℓ a n f) (w) :
    ∑ i, ((f i).signal w)^2 ≤ (band x 1).indicator (fun _ ↦ exp (x+1) * a^2) w := by
  by_cases h : ∃ i, f i w ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hji ↦ by simp [hf.disjoint i j hji.symm w hi]),
      Set.indicator_of_mem (show w ∈ band x 1 from (hf.band_one i).2 w hi)]
    calc
      _ ≤ (exp ((x+1)/2) * a)^2 :=
        pow_le_pow_left₀ ((f i).signal.nonneg _) ((hf.band_one i).signal.1 w) _
      _ = _ := by rw [mul_pow, sq (exp _), ← exp_add, add_halves]
  · push Not at h
    rw [Finset.sum_eq_zero (fun i _ ↦ by simp [h i])]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _

private lemma sumSq_le (hf : Sheet label t x ℓ a n f) (w) :
    ∑ i, ((f i).signal w)^2 ≤ exp (x+1) * a^2 :=
  (hf.sum_sq w).trans (Set.indicator_le_self' (fun _ _ ↦ by positivity) w)

private lemma sum_jump_le (hf : Sheet label t x ℓ a n f) (w z) :
    ∑ i, ((f i).signal (w*z) - (f i).signal w)^2 ≤ 2 * (exp (x+1) * a^2) := by
  rw [two_mul]
  apply le_trans _ (add_le_add (hf.sumSq_le (w*z)) (hf.sumSq_le w))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  nlinarith [mul_nonneg ((f i).signal.nonneg (w*z)) ((f i).signal.nonneg w)]

end

private lemma pointwise (hf : Sheet label t x ℓ a n f) (h : Tidy label u s) (hu : 0 ≤ u)
    {S} (hS : edge label u s t x ℓ ⊆ S) (w) {z} (hz : z ∈ s) :
    ∑ i, ((f i).signal (w*z) - (f i).signal w)^2 ≤
      S.indicator (fun _ ↦ 2 * (exp (x+1) * a^2)) w +
      exp (-u) * (band x 1).indicator (fun _ ↦ exp (x+1) * a^2) w := by
  by_cases hw : w ∈ S
  · rw [Set.indicator_of_mem hw]
    refine (hf.sum_jump_le w z).trans (le_add_of_nonneg_right
      (mul_nonneg (exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)))
  · rw [Set.indicator_of_notMem hw, zero_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hf.sum_sq _) (exp_pos _).le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      h.signal_step hu (hf.piece i) hf.hℓ (fun he ↦ hw (hS he)) hz

lemma tidy_jump (hf : Sheet label t x ℓ a n f) (h : Tidy label u s) (hu : 0 ≤ u)
    {z} (hz : z ∈ s) :
    ∑ i, jump (f i).signal z ≤ 15 * exp (x+1) * a^2 * exp (n-u) := by
  let B := exp (x+1) * a^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let S := toMeasurable (kappa G) (edge label u s t x ℓ)
  have hS : MeasurableSet S := measurableSet_toMeasurable ..
  have hSn : kappa G S ≤ _ := (measure_toMeasurable ..).le.trans (h.edge_le t x ℓ)
  have hi : Integrable (S.indicator (fun _ ↦ 2*B)) (kappa G) := by
    rw [integrable_indicator_iff hS]
    exact integrableOn_const (hSn.trans_lt ENNReal.ofReal_lt_top).ne
  have hj : Integrable ((band x 1).indicator (fun _ ↦ B)) (kappa G) := by
    rw [integrable_indicator_iff (measurableSet_band ..)]
    exact integrableOn_const (by rw [kappa_band]; exact ENNReal.ofReal_ne_top)
  unfold jump
  have hf' := fun i (_ : i ∈ Finset.univ) ↦ integrable_jump (f i).signal.isSignal z
  rw [← integral_finsetSum _ hf']
  calc
    _ ≤ ∫ w, S.indicator (fun _ ↦ 2*B) w +
        exp (-u) * (band x 1).indicator (fun _ ↦ B) w ∂kappa G :=
      integral_mono (integrable_finsetSum _ hf') (hi.add (hj.const_mul _))
        (fun w ↦ hf.pointwise h hu (subset_toMeasurable ..) w hz)
    _ = ((kappa G).real S * 2 + exp (-u)) * B := by
      rw [integral_add hi (hj.const_mul _), integral_const_mul, integral_indicator hS,
        integral_indicator (measurableSet_band ..), setIntegral_const, setIntegral_const,
        measureReal_def _ (band _ _), kappa_band, ENNReal.toReal_ofReal zero_le_one,
        one_smul, smul_eq_mul]
      ring
    _ ≤ (15 * exp (n-u)) * B := by
      have hs : (kappa G).real S ≤ (2*t.card + 5) * exp (-u) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hSn
      apply mul_le_mul_of_nonneg_right _ hB
      rw [sub_eq_add_neg, exp_add]
      have hc : 2*(2*(t.card : ℝ)+5)+1 ≤ 15 * exp n := by
        linarith [hf.card, hf.hn, add_one_le_exp n]
      linarith [mul_le_mul_of_nonneg_right hc (exp_pos (-u)).le]
    _ = _ := by dsimp [B]; ring

end Sheet
end OAI.Analysis.Langlands.Energy
