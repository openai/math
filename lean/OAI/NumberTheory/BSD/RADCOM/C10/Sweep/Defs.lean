module

public import OAI.NumberTheory.BSD.RADCOM.HMat.Block

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Sweep

/-- An unspread centered volume (zero background). -/
abbrev Vol := ∀ {K : Type} [Fintype K], HMat K → ℝ

/-- Interpolate from 1 to c. -/
def path (c s : ℝ) : ℝ := 1 + s * (c - 1)

/-- Log-path slope. -/
def rate (c s : ℝ) : ℝ := (c - 1) / path c s

/-- Leaf length for positive r (always finite). Taken 1 for nonpositive r. -/
def length (a : ℕ) (r : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  if 0 < r then (1 + rate r (i / n : ℝ) / n) ^ a else 1

variable {K : Type}

/-- Bill's HMat evaluated at fraction `s`. -/
def test (r c : ℝ) (b : QCol K) (D : HMat K) (s : ℝ) : HMat (K ⊕ Unit) :=
  HMat.aug (D - (s / path c s) • b.cov) ((path c s)⁻¹ • b)
    (rate c s - rate r s)

/-- Sweeping-kernel bill after eliminating all spread indices,
divided by the determinant power of the deleted minor's spread block.
Exit parameter `r`; residual after eliminating all spread except the
exiting index is `HMat.aug D b c`. -/
def bill (V : Vol) (a : ℕ) [Fintype K] (r c : ℝ) (b : QCol K) (D : HMat K) : ℝ :=
  ⨆ s : Set.Icc (0 : ℝ) 1, path c s ^ a * V (test r c b D s)

/-! ## Elementary length laws -/

variable {c s r r' : ℝ} (a : ℕ) {n : ℕ}

@[simp] lemma path_zero (c : ℝ) : path c 0 = 1 := by simp [path]

@[simp] lemma path_one (c : ℝ) : path c 1 = c := by unfold path; ring

lemma path_pos (hc : 0 < c) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < path c s := by
  unfold path
  rcases hs.1.eq_or_lt with h | h
  · simp [← h]
  · linarith [hs.2, mul_pos h hc]

lemma rate_mono (hr : 0 < r) (h : r ≤ r') (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    rate r s ≤ rate r' s := by
  apply (div_le_div_iff₀ (path_pos hr hs) (path_pos (hr.trans_le h) hs)).mpr
  unfold path
  linarith

lemma rate_le (hr : 0 < r) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    rate r s ≤ r - 1 := by
  apply (div_le_iff₀ (path_pos hr hs)).mpr
  unfold path
  linarith [mul_nonneg hs.1 (sq_nonneg (r - 1))]

lemma frac_mem_nat {i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (i / n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · apply (div_le_one (by positivity : 0 < (n : ℝ))).mpr; exact_mod_cast hi

lemma frac_mem (i : Fin n) :
    (i / n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  frac_mem_nat (Fin.pos i) i.isLt.le

private lemma step (hr : 0 < r) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    path r s * (1 + rate r s / u) = path r (s + 1 / u) := by
  rw [mul_add, mul_one, ← mul_div_assoc]
  rw [rate, mul_div_cancel₀ _ (path_pos hr hs).ne']
  unfold path
  ring

private lemma base_pos (hr : 0 < r) (i : Fin n) :
    0 < 1 + rate r (i / n) / n := by
  rw [← mul_pos_iff_of_pos_left (path_pos hr (frac_mem i)),
    step hr (frac_mem i), ← add_div]
  exact path_pos hr (by exact_mod_cast frac_mem_nat (Fin.pos i) (Nat.succ_le_of_lt i.isLt))

lemma length_pos (r : ℝ) (i : Fin n) : 0 < length a r i := by
  unfold length
  split
  · exact pow_pos (base_pos ‹_› _) _
  · exact zero_lt_one

lemma length_mono (hr : 0 < r) (h : r ≤ r') (i : Fin n) :
    length a r i ≤ length a r' i := by
  rw [length, length, ite_eq_left hr, ite_eq_left (hr.trans_le h)]
  exact pow_le_pow_left₀ (base_pos hr _).le
    (by gcongr; exact rate_mono hr h (frac_mem i)) _

@[simp] lemma length_one (i : Fin n) : length a 1 i = 1 := by simp [length, rate]

lemma length_le_one (hr : r ≤ 1) (i : Fin n) : length a r i ≤ 1 := by
  by_cases h : 0 < r
  · exact (length_mono a h hr i).trans_eq (length_one a i)
  · simp [length, h]

lemma one_le_length (hr : 1 ≤ r) (i : Fin n) : 1 ≤ length a r i :=
  (length_one a i).symm.trans_le (length_mono a zero_lt_one hr i)

lemma length_lower (hr : 0 < r) (i : Fin n) :
    1 + (a : ℝ) * (rate r (i / n) / n) ≤ length a r i := by
  rw [length, ite_eq_left hr]
  exact one_add_mul_le_pow (by linarith [base_pos hr i]) _

private lemma upperAux {r s : ℝ} (hr : 1 ≤ r) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    path r s ^ a ≤ path (r ^ a) s := by
  induction a with
  | zero => simp [path]
  | succ a ih =>
    rw [pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (path_pos (zero_lt_one.trans_le hr) hs).le).trans ?_
    have H := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
      (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (one_le_pow₀ (n := a) hr)))
    unfold path
    linarith

/-- Uniform length excess, using any parameter upper bound ≥1. -/
lemma length_upper (hr : r ≤ r') (h : 1 ≤ r') (i : Fin n) :
    length a r i ≤ 1 + (r' ^ a - 1) / n := by
  have hfrac : (1 / n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa using frac_mem_nat (Fin.pos i) (i := 1) (Fin.pos i)
  have hrr' : length a r i ≤ length a r' i := by
    rcases le_or_gt r 0 with hneg|hpos
    · exact (length_le_one a (hneg.trans zero_le_one) i).trans (one_le_length a h i)
    · exact length_mono a hpos hr i
  apply hrr'.trans
  have hp := zero_lt_one.trans_le h
  rw [length, ite_eq_left hp]
  calc
    _ ≤ (1 + (r' - 1) / n) ^ a :=
      pow_le_pow_left₀ (base_pos hp _).le (by gcongr; exact rate_le hp (frac_mem i)) _
    _ ≤ _ := by simpa only [path, one_div_mul_eq_div] using upperAux a h hfrac

open Finset

lemma prod_length (hn : 0 < n) (hr : 0 < r) :
    ∏ i : Fin n, length a r i = r ^ a := by
  let f (i : ℕ) := 1 + rate r (i / n) / n
  have aux (k : ℕ) (hk : k ≤ n) : ∏ i ∈ range k, f i = path r (k / n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      rw [prod_range_succ, ih hk', Nat.cast_succ, add_div]
      exact step hr (frac_mem_nat hn hk') _
  simp only [length, hr, ite_true, prod_pow]
  change (∏ i : Fin n, f i) ^ a = _
  rw [Fin.prod_univ_eq_prod_range, aux n le_rfl, div_self (by positivity), path_one]

lemma prod_length_le (hn : 0 < n) (r : ℝ) (S : Finset (Fin n)) :
    ∏ i ∈ S, length a r i ≤ (max 1 r) ^ a := by
  rcases le_total r 1 with h|h
  · rw [max_eq_left h, one_pow]
    exact prod_le_one₀ (fun i _ => (length_pos a r i).le) (fun i _ => length_le_one a h i)
  · rw [max_eq_right h, ← prod_length a hn (zero_lt_one.trans_le h)]
    exact prod_le_prod_of_subset_of_one_le₀ (subset_univ S)
      (fun i _ => (length_pos a r i).le) (fun i _ _ => one_le_length a h i)

end OAI.NumberTheory.BSD.RADCOM.C10.Sweep
