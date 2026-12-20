module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Lattice

/-!
# Signed digits and two error counters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

private lemma char (n : ℤ) (h : |n| ≤ 1) : ∃ s : SignType, (n : ℚ) = s := by
  rw [abs_le] at h
  obtain ⟨_, _⟩ := h
  interval_cases n
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

lemma exists_digits {m : ℕ} {x : ℚ} (h : Coeff m x) :
    ∃ f : Fin (m + 1) → SignType, (∑ j, (2 : ℚ) ^ j.val * (f j : ℚ)) = x := by
  obtain ⟨n, rfl⟩ := h.whole
  have hn : |n| ≤ 2 ^ m := by exact_mod_cast h.bound
  clear h
  induction m generalizing n with
  | zero =>
    obtain ⟨s, e⟩ := char n (by simpa using hn)
    exact ⟨fun _ => s, by simp [e]⟩
  | succ m ih =>
    rw [pow_succ, abs_le] at hn
    obtain ⟨f, ef⟩ := ih (n := n / 2) (by rw [abs_le]; omega)
    obtain ⟨s, e⟩ := char (n % 2) (by rw [abs_le]; omega)
    refine ⟨Fin.cons s f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      pow_zero, one_mul, pow_succ', mul_assoc, ← Finset.mul_sum, ef, ← e]
    exact_mod_cast Int.emod_add_mul_ediv n 2

private lemma ztwo {a b : ℤ} (h : a ≤ b) : (2 : ℚ) ^ a ≤ 2 ^ b :=
  zpow_right_mono₀ (by norm_num) h

private lemma zadd (a b : ℤ) : (2 : ℚ) ^ a * 2 ^ b = 2 ^ (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0) _ _).symm

private lemma lowAux {m ℓ : ℕ} (hm : 2 ≤ m) {x y : ℚ}
    (ht : |x + y| ≤ 1) (hx : |x| ≤ 2 ^ (-(ℓ : ℤ))) {c : ℤ} {f g : ℚ}
    (hf : |f| ≤ 2 ^ (c + ℓ)) (hg : |g| ≤ 2 ^ c) :
    |x * f + y * g| ≤ 2 ^ (c + m) := by
  have hx1 : |x| ≤ 1 := by
    simpa using hx.trans (ztwo (b := 0) (by omega))
  have hy : |y| ≤ 2 := by
    rw [abs_le] at ht hx1 ⊢
    constructor <;> linarith
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hx hf (abs_nonneg _) (by positivity))
    (mul_le_mul hy hg (abs_nonneg _) (by norm_num))).trans ?_
  rw [zadd, show -(ℓ : ℤ) + (c + ℓ) = c by omega, ← zadd, zpow_natCast]
  have : (2 : ℚ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  nlinarith [show 0 ≤ (2 : ℚ) ^ c by positivity]

variable {M : Market} {D : Type} {r : Request M.S D}

lemma balance_of_low {I J : Type} [Fintype I] [Fintype J] {m b L H : ℕ} (hm : 2 ≤ m)
    (l : I ⊕ J → Leaf M r) (x)
    (ht : (∑ i, (l i).ticket x) = ask x)
    (hl : |∑ i, (l (.inl i)).ticket x| ≤ 2 ^ (-↑(L * b) : ℤ))
    (hi : ∀ i, (l (.inl i)).lo = b)
    (hj : ∀ j, (l (.inr j)).lo = 0)
    (he : ∀ i, (↑(H * (l i).hi) : ℤ) - ↑(L * m) ≤ (l i).exponent) :
    Balance L H m (fun i => (l i).lo) (fun i => (l i).hi) (fun i => (l i).ticket x) where
  low f c hf := by
    rw [Fintype.sum_sum_type] at ht ⊢
    simp only [hi, hj, ← Finset.sum_mul]
    refine lowAux hm ?_ hl (hf _) (by simpa using hf 0)
    rw [ht]; simpa using (rs_coeff x).bound
  high := Balance.high_of_ent (fun i =>
    (Ent.power.mul (Ent.whole ((l i).core_coeff x).whole)).mono (by simpa using he i))

lemma fallback_series [Fintype D] {m} (lo hi : ℕ) (e : ℤ) {t : Pins r.width → ℚ}
    (h : ∀ x, Coeff m (t x)) :
    ∃ l : Fin (m + 1) → Leaf M r,
      (∀ j, (l j).width = M.publicLen (2 * qty r.width) ∧
        (l j).lo = lo ∧ (l j).hi = hi ∧ e ≤ (l j).exponent) ∧
      ∀ x, (∑ j, (l j).ticket x) = 2 ^ e * t x := by
  choose f hf using fun x => exists_digits (h x)
  refine ⟨fun j => ⟨Term.fallback M r (fun x => f x j), e + j.val, lo, hi⟩,
    fun j => ⟨rfl, rfl, rfl, by simp⟩, fun x => ?_⟩
  simp [Leaf.ticket, Term.core_fallback, ← zadd, mul_assoc, ← Finset.mul_sum, hf]

lemma term_series {m} (e : ℤ) (T : Term M r) {a} (h : Coeff m a) :
    ∃ l : Fin (m + 1) → Leaf M r,
      (∀ j, (l j).width = T.width ∧ (l j).lo = 0 ∧ (l j).hi = 0 ∧ e ≤ (l j).exponent) ∧
      ∀ x, (∑ j, (l j).ticket x) = 2 ^ e * (a * T.core x) := by
  obtain ⟨f, hf⟩ := exists_digits h
  refine ⟨fun j => ⟨T.mul (f j), e + j.val, 0, 0⟩, fun j => ⟨rfl, rfl, rfl, by simp⟩, fun x => ?_⟩
  simp only [Leaf.ticket, Term.core_mul, ← zadd, zpow_natCast, ← hf,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

lemma abs_scaled {m d a : ℕ} (hd : m + a ≤ d)
    {x} (h : Coeff m x) :
    |(2 : ℚ) ^ (-(d : ℤ)) * x| ≤ 2 ^ (-(a : ℤ)) := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (-(d : ℤ)))]
  refine (mul_le_mul_of_nonneg_left h.bound (by positivity)).trans ?_
  rw [← zpow_natCast, zadd]
  exact ztwo (by omega)

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
