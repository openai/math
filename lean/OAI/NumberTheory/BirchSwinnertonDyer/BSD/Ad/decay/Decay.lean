module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PadTiny

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Exponential profile calculus

A single real parameter K controls both prefactor and rate;
`decay K d = max 1 K * exp (-(max 0 d)/max 1 K)`. Operations on the
parameter to simplify sums, tails, shifts and rescaling.
-/

namespace decay

private abbrev M (K : ℝ) := max 1 K

variable {K L d e : ℝ}

lemma nonneg (K d : ℝ) : 0 ≤ decay K d := (decay_pos K d).le

lemma antitone (K : ℝ) : Antitone (decay K) := fun _ _ h ↦ decay_mono le_rfl h

lemma mono (h : K ≤ L) (d : ℝ) : decay K d ≤ decay L d := decay_mono h le_rfl

lemma le_max (K d : ℝ) : decay K d ≤ max 1 K := by
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

lemma exp_le {A a : ℝ} (ha : 0 < a)
    (hA : A ≤ max 1 K) (ha' : a ≤ max 1 K) (d : ℝ) :
    A * Real.exp (-max 0 d / a) ≤ decay K d := by
  unfold decay
  rw [neg_div,neg_div]
  gcongr

def scale (A K : ℝ) : ℝ := max 1 A * max 1 K

lemma mul_le (A K d : ℝ) :
    A * decay K d ≤ decay (scale A K) d := by
  unfold decay
  rw [← mul_assoc]
  apply exp_le (by positivity)
  · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans (le_max_right ..)
  · exact (le_mul_of_one_le_left (by positivity) (le_max_left _ _)).trans (le_max_right ..)

def plus (K L : ℝ) : ℝ := scale 2 (max K L)

lemma add_le (K L d : ℝ) :
    decay K d + decay L d ≤ decay (plus K L) d := by
  apply le_trans _ (mul_le 2 (max K L) d)
  rw [two_mul]
  exact add_le_add (mono (le_max_left ..) d) (mono (le_max_right ..) d)

lemma sum_same {ι : Type*} (s : Finset ι) {f : ι → ℝ} (h : ∀ i ∈ s, f i ≤ decay K d) :
    ∑ i ∈ s, f i ≤ decay (scale s.card K) d := by
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le ..

/-- Allow d ≤ a·e + b for e>0. -/
def pull (a b K : ℝ) : ℝ :=
  let A := max 1 a
  let B := max 0 b
  max (A * max 1 K) (max 1 K * Real.exp (B / (A * max 1 K)))

lemma pull_bound (a b K : ℝ) {d e : ℝ} (h : d ≤ a * max 0 e + b) :
    decay K e ≤ decay (pull a b K) d := by
  let C := M a * M K
  have hC : 0 < C := by unfold C; positivity
  let B := max 0 b
  apply le_trans _ (exp_le hC
    (A := M K * Real.exp (B / C))
    ((le_max_right ..).trans (le_max_right ..))
    ((le_max_left ..).trans (le_max_right ..)) d)
  rw [decay, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, ← add_div, show -max 0 e / M K = -(M a * max 0 e) / C from by
    unfold C; field_simp]
  rw [div_le_div_iff_of_pos_right hC]
  have : max 0 d ≤ M a * max 0 e + B := by
    refine max_le (by unfold B; positivity) (h.trans ?_)
    gcongr
    · exact le_max_right ..
    · exact le_max_right ..
  linarith only [this]

lemma pull_of (a b K : ℝ) {d e : ℝ} (ha : 0 ≤ a) (h : d ≤ a * e + b) :
    decay K e ≤ decay (pull a b K) d :=
  pull_bound a b K (h.trans (by gcongr; exact le_max_right ..))

lemma shift (K b : ℝ) {d e : ℝ} (h : d ≤ e + b) :
    decay K e ≤ decay (pull 1 b K) d :=
  pull_of _ _ _ (by norm_num) (by simpa)

lemma const (K b : ℝ) {d : ℝ} (h : d ≤ b) :
    K ≤ decay (pull 1 b K) d := by
  apply le_trans _ (shift K b (e := 0) (by simpa))
  rw [decay_zero]; exact le_max_right ..

lemma sqrt_le (K d : ℝ) : √(decay K d) ≤ decay (scale 2 K) d := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨nonneg .., ?_⟩
  have hm : 1 ≤ M K := le_max_left ..
  have h2 : 1 ≤ 2 * M K := by linarith only [hm]
  unfold decay
  rw [mul_pow, ← Real.exp_nat_mul, scale, max_eq_right (show (1:ℝ) ≤ 2 by norm_num),
    max_eq_right h2, Nat.cast_ofNat]
  rw [mul_div, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  gcongr
  nlinarith only [hm]

lemma two_pow_le (d : ℝ) (h : 0 ≤ d) : (2:ℝ)^(-d) ≤ decay ((Real.log 2)⁻¹) d := by
  rw [Real.rpow_def_of_pos (by norm_num), ← one_mul (Real.exp _)]
  have hL := Real.log_pos (show (1:ℝ)<2 by norm_num)
  simpa only [div_inv_eq_mul,mul_comm (-d) _,max_eq_right h] using
    (exp_le (a := (Real.log 2)⁻¹) (K := (Real.log 2)⁻¹) (by positivity)
      (le_max_left ..) (le_max_right ..) d)

def ratio (K : ℝ) := Real.exp (-1 / max 1 K)

lemma ratio_lt (K : ℝ) : ratio K < 1 := by
  rw [ratio, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

def tail (K d : ℝ) := decay K d / (1 - ratio K)

def total (K : ℝ) := scale (1 - ratio K)⁻¹ K

lemma tail_nonneg (K d : ℝ) : 0 ≤ tail K d :=
  div_nonneg (nonneg ..) (sub_nonneg.mpr (ratio_lt K).le)

lemma tail_le (K d : ℝ) : tail K d ≤ decay (total K) d := by
  rw [tail,div_eq_inv_mul]
  exact mul_le ..

lemma tail_add (K : ℝ) {d : ℝ} (h : 0 ≤ d) :
    decay K d + tail K (d+1) = tail K d := by
  have e : decay K (d+1) = decay K d * ratio K := by
    rw [decay,decay,max_eq_right (by positivity : 0 ≤ d+1),max_eq_right h,neg_add,
      add_div,Real.exp_add,mul_assoc]
    rfl
  rw [tail,tail,e]
  have := sub_pos.mpr (ratio_lt K)
  field_simp
  ring

lemma sum_spaced {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hex : Pairwise (fun i j ↦ 1 ≤ |g i - g j|))
    (hd : 0 ≤ d) (h : ∀ i ∈ s, d ≤ g i) :
    ∑ i ∈ s, decay K (g i) ≤ tail K d := by
  classical
  induction s using Finset.strongInductionOn generalizing d with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [Finset.sum_empty]; exact tail_nonneg ..
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image g hs
    rw [← Finset.add_sum_erase s _ hi, ← tail_add K hd]
    refine add_le_add (antitone K (h i hi))
      (ih _ (Finset.erase_ssubset hi) (by positivity) ?_)
    intro j hj
    obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
    have : 1 ≤ |g j - g i| := hex ne
    rw [abs_of_nonneg (sub_nonneg.mpr (hmin _ hj))] at this
    linarith only [this,h i hi]

lemma sum_left (s : Finset ℤ) (h : ℝ) (hd : 0 ≤ d) (h' : ∀ j ∈ s, d ≤ h - j) :
    ∑ j ∈ s, decay K (h - j) ≤ decay (total K) d := by
  refine (sum_spaced s (fun j => h - j) ?_ hd h').trans (tail_le ..)
  intro i j ne
  rw [sub_sub_sub_cancel_left]
  exact_mod_cast (show 1 ≤ |j-i| from abs_pos.mpr (sub_ne_zero.mpr ne.symm))

lemma sum_right (s : Finset ℤ) (h : ℝ) (hd : 0 ≤ d) (h' : ∀ j ∈ s, d ≤ j - h) :
    ∑ j ∈ s, decay K (j - h) ≤ decay (total K) d := by
  refine (sum_spaced s (fun j => j - h) ?_ hd h').trans (tail_le ..)
  intro i j ne
  rw [sub_sub_sub_cancel_right]
  exact_mod_cast (show 1 ≤ |i-j| from abs_pos.mpr (sub_ne_zero.mpr ne))

def cross (K L : ℝ) : ℝ := pull 2 0 (plus (total K) (total L))

lemma sum_cross (s : Finset ℤ) (l r : ℝ) (h : l ≤ r) (f : ℤ → ℝ)
    (hf : ∀ j ∈ s, j ≤ r → f j ≤ decay K (r - j))
    (hg : ∀ j ∈ s, l ≤ j → f j ≤ decay L (j - l)) :
    ∑ j ∈ s, f j ≤ decay (cross K L) (r - l) := by
  let d := (r-l)/2
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr h) (by norm_num)
  let p := fun j : ℤ => d ≤ r - j
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  apply le_trans _ (pull_of 2 0 (plus (total K) (total L)) (e := d)
    (by norm_num) (by unfold d; linarith))
  refine le_trans (add_le_add ?_ ?_) (add_le ..)
  · refine le_trans (Finset.sum_le_sum ?_) (sum_left _ r hd (fun _ hj => (Finset.mem_filter.mp hj).2))
    intro j hj
    obtain ⟨hj,hp⟩ := Finset.mem_filter.mp hj
    exact hf j hj (sub_nonneg.mp (hd.trans hp))
  · have hm : ∀ j ∈ s.filter (fun i => ¬p i), d ≤ j - l := by
      intro j hj
      have hb : r - j < (r-l)/2 := lt_of_not_ge (Finset.mem_filter.mp hj).2
      unfold d; linarith
    refine le_trans (Finset.sum_le_sum ?_) (sum_right _ l hd hm)
    exact fun j hj => hg _ (Finset.mem_filter.mp hj).1 (sub_nonneg.mp (hd.trans (hm _ hj)))

open Real in
lemma entropy_sqrt (p : ℝ) : binEntropy p ≤ 2 * √p := by
  rcases le_or_gt p 0 with hp | hp
  · exact (binEntropy_nonpos_of_nonpos hp).trans (by positivity)
  rcases le_or_gt 1 p with hp' | hp'
  · exact (binEntropy_nonpos_of_one_le hp').trans (by positivity)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  have hq := sub_pos.mpr hp'
  have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hq) hq.le
  rw [mul_sub,mul_inv_cancel₀ hq.ne'] at hh
  have hs : 0 < √p := by positivity
  have hs' := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hs) hp.le
  have hs'' : p * (√p)⁻¹ = √p := by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', mul_self_sqrt hp.le]
  rw [log_sqrt hp.le, mul_sub, hs''] at hs'
  linarith

lemma entropy_le {p : ℝ} (h : p ≤ decay K d) :
    Real.binEntropy p ≤ decay (scale 2 (scale 2 K)) d :=
  (entropy_sqrt p).trans <|
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h).trans (sqrt_le ..)) (by norm_num)).trans
      (mul_le ..)

end decay

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
