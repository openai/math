module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Schedule
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Repeat

/-!
# Seeding the high sensors

Use prime excess to add the first-stage batches together, as a single block. One
center for each logarithmic midpoint of an interval of `H`, shifted back by `log X`.
This is the only stage that needs an explicit bound on the budget of the prior history.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

private def hi : ℝ := s.b / s.X
private def lo : ℝ := (1 / s.b) / s.X

private lemma b_pos : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
private lemma m_ge : 2 ≤ (s.m : ℝ) := by exact_mod_cast s.m_ge
private lemma m_pos : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
private lemma b_ge : 2 ≤ (s.b : ℝ) := by exact_mod_cast s.b_ge

private lemma hi_pos : 0 < hi s := div_pos (b_pos s) s.X_pos
private lemma lo_pos : 0 < lo s := div_pos (one_div_pos.mpr (b_pos s)) s.X_pos

private lemma ratio : hi s / lo s = (s.b : ℝ) ^ 2 := by
  rw [hi, lo, div_div_div_cancel_right₀ s.X_pos.ne']
  field_simp

private lemma small : hi s * s.m < 1 / s.b := by
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (m_ge s)
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_lt_div_iff₀ s.X_pos (b_pos s), one_mul]
  calc
    _ = (s.m : ℝ) * (s.b : ℝ) ^ 2 := by ring
    _ < (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 100 :=
      mul_lt_mul_of_pos_of_nonneg' (lt_self_pow₀ hm (by decide))
        (pow_le_pow_right₀ hb (by decide)) (pow_pos (b_pos s) _) (sq_nonneg _)
    _ = _ := s.X_eq.symm

private lemma old_cost : hi s * budget s ≤ 1 / 2 := by
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_le_div_iff₀ s.X_pos (by norm_num), one_mul, s.X_eq, budget]
  calc
    _ ≤ (s.b : ℝ) * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60) * s.b :=
      mul_le_mul_of_nonneg_left (b_ge s) (by positivity)
    _ = (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 62 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (sq_nonneg _)

private lemma radius_gap : (radius P).outer ≤ P.c / 4 := min_le_right ..

private lemma core_gap : (radius P).inner ≤ (radius P).outer := by
  unfold Radius.inner
  linarith [(radius P).outer_pos]

private def mid (i : ℝ × ℝ) :=
  (log i.1 + log i.2) / 2 - log s.X

private lemma mid_apart {i j : ℝ × ℝ} (hi : i ∈ s.H.intervals) (hj : j ∈ s.H.intervals)
    (hne : i ≠ j) : 2 * (radius P).inner ≤ |mid s i - mid s j| := by
  have h : (radius P).inner ≤ P.c / 4 := core_gap.trans radius_gap
  have h₁ := s.regH.length i hi
  have h₂ := s.regH.length j hj
  unfold mid
  rcases s.H.separated i hi j hj hne with hij | hji
  · exact le_abs.mpr (Or.inr (by
      linarith [P.c_pos, log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) hij]))
  · exact le_abs.mpr (Or.inl (by
      linarith [P.c_pos, log_le_log ((s.H.pos j hj).trans (s.H.lt j hj)) hji]))

private def centers := s.H.intervals.image (mid s)

private lemma count : (centers s).card = s.H.card := by
  refine Finset.card_image_iff.mpr ?_
  intro i hi j hj he
  by_contra hne
  have h := mid_apart s hi hj hne
  rw [he, sub_self, abs_zero] at h
  linarith [(radius P).inner_pos]

private lemma covered {z x : ℝ} (hz : z ∈ centers s)
    (hx : 0 < x) (h : |log x - z| ≤ (radius P).outer) :
    x * s.X ∈ s.H.carrier := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  have hmid := abs_le.mp (h.trans radius_gap)
  unfold mid at hmid
  apply s.H.interval_subset hi
  have hlen := s.regH.length i hi
  have hi₁ := s.H.pos i hi
  have hi₂ := hi₁.trans (s.H.lt i hi)
  have hx' := mul_pos hx s.X_pos
  rw [Set.mem_Icc, ← log_le_log_iff hi₁ hx', ← log_le_log_iff hx' hi₂, log_mul hx.ne' s.X_pos.ne']
  constructor <;> linarith [P.c_pos]

private lemma bounds {x : ℝ} (h : x * s.X ∈ s.H.carrier) :
    x ∈ Set.Icc (lo s) (hi s) :=
  ⟨(div_le_iff₀ s.X_pos).mpr (s.regH.subset h).1,
    (le_div_iff₀ s.X_pos).mpr (s.regH.subset h).2⟩

private def seedBlock : Block :=
  (centers s).toList.map (Batch.mk .first)

private lemma mem_centers {b : Batch} (hb : b ∈ seedBlock s) : b.center ∈ centers s := by
  obtain ⟨_, hz, rfl⟩ := List.mem_map.mp hb
  exact Finset.mem_toList.mp hz

private lemma window_covered {b : Batch} (hb : b ∈ seedBlock s)
    {x : ℝ} (hx : x ∈ b.window (radius P)) : x * s.X ∈ s.H.carrier :=
  covered s (mem_centers s hb) (Batch.mem_window.mp hx).1 (Batch.mem_window.mp hx).2

private lemma seed_pool :
    Pool (radius P) (log (hi s)) .first [seedBlock s] (centers s) where
  apart := by
    intro z hz y hy hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact mid_apart s hi hj (fun h => hne (congrArg _ h))
  bound z hz := by
    rw [le_log_iff_exp_le (hi_pos s)]
    refine (bounds s (covered s hz (exp_pos _) ?_)).2
    rw [log_exp, add_sub_cancel_left, abs_of_pos (radius P).inner_pos]
    exact core_gap
  used z hz := by
    rw [List.flatten_singleton]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr hz)

private def empty : Band := ⟨∅, by simp, by simp, by simp⟩

private lemma carrier_empty : empty.carrier = ∅ := by simp [Band.carrier, empty]

private lemma primes_empty (x : ℝ) : empty.primes x = ∅ := by
  ext
  simp [Band.mem_primes, carrier_empty]

variable {wa wb : Nat.Primes → ℝ} {d : ℕ} {C gain : ℝ}

private lemma seed_surplus (hex : BandExcess s.b s.m q s.H s.core d wa)
    (hg : 2 ≤ gain) (hh : C * √(log s.m) + gain ≤ s.b) :
    Surplus s wa wb (height s d C) [] (seedBlock s) empty gain (lo s) (hi s) where
  gain_ge := hg
  lo_pos := lo_pos s
  hi_pos := hi_pos s
  bounds b hb :=
    bounds s (window_covered s hb ⟨(b.left_lt_scale _).le, (b.scale_lt_right _).le⟩)
  disjoint := by simp [carrier_empty]
  backing := by simp [carrier_empty]
  cutoff b hb x hx p hp := by
    simp only [primes_empty, Finset.notMem_empty, or_false, Band.mem_primes] at hp
    have hxpos := (Batch.mem_window.mp hx).1
    have hxhi := (bounds s (window_covered s hb hx)).2
    have : x * s.m < x * p.val :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxhi (m_pos s).le)
        ((small s).trans_le (s.regL.subset (s.regL.core_subset hp)).1)
    exact_mod_cast (mul_lt_mul_iff_right₀ hxpos).mp this
  enough b hb x hx := by
    have he : log q / d + (s.b : ℝ) / s.m ≤ s.core.weight (x * s.X / s.X) wa :=
      hex _ (window_covered s hb hx)
    rw [mul_div_cancel_right₀ _ s.X_pos.ne'] at he
    rw [height, add_assoc, show empty.weight x wb = 0 by simp [Band.weight, primes_empty], add_zero]
    calc
      _ ≤ (s.m : ℝ) * (log q / d) + s.b := add_le_add_right hh _
      _ = s.m * (log q / d + (s.b : ℝ) / s.m) := by rw [mul_add, mul_div_cancel₀ _ (m_pos s).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left he (m_pos s).le

/-- Add the first block and produce a large pool of centers. -/
public lemma seed {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hex : BandExcess s.b s.m q s.H s.core d wa)
    (hg : 2 ≤ gain) (hh : C * √(log s.m) + gain ≤ s.b)
    (hnew : 8 * exp (-gain / 2) * s.H.card * (s.b : ℝ) ^ 2 ≤ 1 / 2) :
    ∃ cap hist centers, exp cap < 1 / s.b ∧
      Pool (radius P) cap .first hist centers ∧
      P.c * log s.m ≤ centers.card ∧ cost hist ≤ cost [] + 1 := by
  refine ⟨_, _, _, ?_, seed_pool s, by rw [count]; exact s.regH.le_card, ?_⟩
  · rw [exp_log (hi_pos s)]
    exact lt_of_le_of_lt
      (le_mul_of_one_le_right (hi_pos s).le (one_le_two.trans (m_ge s))) (small s)
  obtain ⟨U, hU, hcost⟩ := hstep []
  refine (hcost (seed_surplus s hex hg hh)).trans ?_
  have hold :=
    (mul_le_mul_of_nonneg_left (hU rfl) (hi_pos s).le).trans (old_cost s)
  rw [ratio, show (seedBlock s).length = s.H.card by simp [seedBlock, count], add_assoc]
  exact add_le_add_right ((add_le_add hold hnew).trans (by norm_num)) _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
