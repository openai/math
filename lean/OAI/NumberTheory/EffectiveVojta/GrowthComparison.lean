module

public import Mathlib.Algebra.Order.Ring.StandardPart
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Growth comparisons and standard part

For a nonnegative scale `H`, `Modest H x` means `x = O(H)`, `Little H x`
means `x = o(H)`, and `Minor H x` means `x ≤ o(H)`. `Limited` and `Tiny`
specialize boundedness and infinitesimality to scale one. `Unlimited x`
requires `x` to exceed every standard natural number.

The standard part `st x` defaults to zero outside the limited elements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ArchimedeanClass

variable {K : Type*}

/-- Positive unlimited (also used at a natural-number sort). -/
def Unlimited [LT K] [NatCast K] (x : K) := ∀ n : ℕ, (n : K) < x

section
variable [AddMonoidWithOne K] [Preorder K] {x y : K}

lemma Unlimited.pos (h : Unlimited x) : 0 < x := by simpa using h 0
lemma Unlimited.nonneg (h : Unlimited x) : 0 ≤ x := h.pos.le
lemma Unlimited.one_lt (h : Unlimited x) : 1 < x := by simpa using h 1

lemma Unlimited.mono (h : Unlimited x) (hxy : x ≤ y) : Unlimited y :=
  fun n => (h n).trans_le hxy

end

variable [Field K] [LinearOrder K]

def Limited [IsStrictOrderedRing K] (x : K) := ∃ n : ℕ, |x| ≤ (n : K)

def Modest [IsStrictOrderedRing K] (H x : K) := ∃ n : ℕ, |x| ≤ n * H
def Little [IsStrictOrderedRing K] (H x : K) := ∀ n : ℕ, n * |x| ≤ H
def Minor [IsStrictOrderedRing K] (H x : K) := ∀ n : ℕ, n * x ≤ H
variable [IsStrictOrderedRing K]
abbrev Tiny (x : K) := Little 1 x
def st (x : K) := stdPart x

variable {H H' x y z : K}
variable {ι : Type*} {s : Finset ι} {f : ι → K}

lemma modest_iff_mk (hH : 0 ≤ H) : Modest H x ↔ mk H ≤ mk x := by
  simp only [Modest, mk_le_mk, abs_of_nonneg hH, nsmul_eq_mul]

@[simp] lemma modest_one_iff : Modest 1 x ↔ Limited x := by
  simp only [Modest, Limited, mul_one]

lemma limited_iff_mk : Limited x ↔ 0 ≤ mk x := by
  rw [← modest_one_iff, modest_iff_mk zero_le_one, mk_one]

lemma Little.lt (h : Little H x) (hH : 0 < H) (n : ℕ) : n * |x| < H := by
  have h' := h (2 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at h'
  linarith

lemma little_iff_mk (hH : 0 < H) : Little H x ↔ mk H < mk x := by
  simp only [mk_lt_mk, abs_of_pos hH, nsmul_eq_mul]
  exact ⟨fun h => h.lt hH, fun h n => (h n).le⟩

lemma tiny_iff_mk : Tiny x ↔ 0 < mk x := by
  rw [Tiny, little_iff_mk zero_lt_one, mk_one]

lemma modest_iff_limited_div (hH : 0 < H) : Modest H x ↔ Limited (x / H) := by
  simp only [Modest, Limited, abs_div, abs_of_pos hH, div_le_iff₀ hH]

lemma little_iff_tiny_div (hH : 0 < H) : Little H x ↔ Tiny (x / H) := by
  simp only [Tiny, Little, abs_div, abs_of_pos hH, ← mul_div_assoc, div_le_iff₀ hH, one_mul]

lemma Modest.limited_div (h : Modest H x) : Limited (x / H) := by
  obtain ⟨n, hn⟩ := h
  rcases eq_or_ne H 0 with rfl | hnz
  · exact ⟨0, by simp⟩
  · refine ⟨n, ?_⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hnz)]
    exact hn.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n))

lemma unlimited_abs_iff : Unlimited |x| ↔ ¬ Limited x := by
  simp only [Unlimited, Limited, not_exists, not_le]

lemma unlimited_iff (hx : 0 ≤ x) : Unlimited x ↔ ¬ Limited x := by
  rw [← unlimited_abs_iff, abs_of_nonneg hx]

lemma limited_or_unlimited (hx : 0 ≤ x) : Limited x ∨ Unlimited x :=
  (em _).imp_right (unlimited_iff hx).mpr


lemma Unlimited.not_limited (h : Unlimited x) : ¬ Limited x := (unlimited_iff h.nonneg).mp h

lemma Unlimited.gt_abs (h : Unlimited x) (hy : Limited y) : |y| < x := by
  obtain ⟨n, hn⟩ := hy
  exact hn.trans_lt (h n)

lemma Unlimited.gt (h : Unlimited x) (hy : Limited y) : y < x :=
  (le_abs_self y).trans_lt (h.gt_abs hy)

lemma Unlimited.mk_lt (h : Unlimited x) : mk x < 0 :=
  lt_of_not_ge (limited_iff_mk.not.mp h.not_limited)

lemma Unlimited.tiny_inv (h : Unlimited x) : Tiny x⁻¹ := by
  simp only [Tiny, Little, abs_of_pos (inv_pos.mpr h.pos), ← div_eq_mul_inv, div_le_iff₀ h.pos, one_mul]
  exact fun n => (h n).le

/-! ## Modest -/

namespace Modest

lemma zero : Modest H 0 := ⟨0, by simp⟩
lemma self (hH : 0 ≤ H) : Modest H H := ⟨1, by simp [abs_of_nonneg hH]⟩

lemma of_abs_le (hx : Modest H x) (hy : |y| ≤ |x|) : Modest H y :=
  hx.imp fun _ => le_trans hy

lemma of_le (hx : Modest H x) (hy : 0 ≤ y) (hyx : y ≤ x) : Modest H y :=
  hx.of_abs_le (by rw [abs_of_nonneg hy]; exact hyx.trans (le_abs_self x))

lemma mono (hx : Modest H x) (h : H ≤ H') : Modest H' x :=
  hx.imp fun n hn => hn.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))

lemma abs (hx : Modest H x) : Modest H |x| := hx.of_abs_le (abs_abs x).le
lemma neg (hx : Modest H x) : Modest H (-x) := hx.of_abs_le (abs_neg x).le

lemma add (hx : Modest H x) (hy : Modest H y) : Modest H (x + y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  refine ⟨n + m, ?_⟩
  rw [Nat.cast_add, add_mul]
  exact (abs_add_le x y).trans (add_le_add hn hm)

lemma sub (hx : Modest H x) (hy : Modest H y) : Modest H (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma mul (hx : Modest H x) (hy : Modest H' y) : Modest (H * H') (x * y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  refine ⟨n * m, ?_⟩
  rw [abs_mul, Nat.cast_mul, mul_mul_mul_comm (n : K) (m : K)]
  exact mul_le_mul hn hm (abs_nonneg y) ((abs_nonneg x).trans hn)


lemma mul_limited (hx : Modest H x) (hy : Limited y) : Modest H (x * y) := by
  simpa only [mul_one] using hx.mul (modest_one_iff.mpr hy)

lemma trans (hx : Modest H x) (h : Modest H' H) : Modest H' x := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := h
  refine ⟨n * m, ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left ((le_abs_self H).trans hm) (Nat.cast_nonneg n))

lemma max (hx : Modest H x) (hy : Modest H y) : Modest H (max x y) := by
  rcases max_choice x y with h | h
  · rwa [h]
  · rwa [h]

lemma min (hx : Modest H x) (hy : Modest H y) : Modest H (min x y) := by
  rcases min_choice x y with h | h
  · rwa [h]
  · rwa [h]

lemma of_le_of_le (hx : Modest H x) (hz : Modest H z) (h₁ : x ≤ y) (h₂ : y ≤ z) :
    Modest H y := by
  rcases le_total 0 y with h | h
  · exact hz.of_le h h₂
  · simpa only [neg_neg] using (hx.neg.of_le (neg_nonneg.mpr h) (neg_le_neg h₁)).neg

lemma sum (h : ∀ i ∈ s, Modest H (f i)) : Modest H (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Modest H) (fun _ _ => add) zero h

lemma sup' (hne : s.Nonempty) (h : ∀ i ∈ s, Modest H (f i)) :
    Modest H (s.sup' hne f) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hne f
  exact he.symm ▸ h i hi

end Modest


/-! ## Limited -/

lemma Limited.modest_one (hx : Limited x) : Modest 1 x := modest_one_iff.mpr hx

lemma Limited.modest_of_one_le (hx : Limited x) (hH : 1 ≤ H) : Modest H x :=
  hx.modest_one.mono hH

lemma Limited.modest (hx : Limited x) (hH : Unlimited H) : Modest H x :=
  hx.modest_of_one_le hH.one_lt.le

lemma Limited.mul_modest (hx : Limited x) (hy : Modest H y) : Modest H (x * y) := by
  rw [mul_comm]
  exact hy.mul_limited hx

namespace Limited

lemma zero : Limited (0 : K) := modest_one_iff.mp Modest.zero
lemma one : Limited (1 : K) := modest_one_iff.mp (Modest.self zero_le_one)
lemma natCast (n : ℕ) : Limited (n : K) := limited_iff_mk.mpr (mk_natCast_nonneg n)
lemma intCast (n : ℤ) : Limited (n : K) := limited_iff_mk.mpr (mk_intCast_nonneg n)
lemma ratCast (q : ℚ) : Limited (q : K) := limited_iff_mk.mpr (mk_ratCast_nonneg q)
lemma ofNat (n : ℕ) [n.AtLeastTwo] : Limited (ofNat(n) : K) := natCast n

lemma of_abs_le (hx : Limited x) (hy : |y| ≤ |x|) : Limited y :=
  modest_one_iff.mp (hx.modest_one.of_abs_le hy)

lemma of_le (hx : Limited x) (hy : 0 ≤ y) (hyx : y ≤ x) : Limited y :=
  modest_one_iff.mp (hx.modest_one.of_le hy hyx)

lemma of_le_of_le (hx : Limited x) (hz : Limited z) (h₁ : x ≤ y) (h₂ : y ≤ z) :
    Limited y :=
  modest_one_iff.mp (hx.modest_one.of_le_of_le hz.modest_one h₁ h₂)

lemma abs (hx : Limited x) : Limited |x| := modest_one_iff.mp hx.modest_one.abs
lemma neg (hx : Limited x) : Limited (-x) := modest_one_iff.mp hx.modest_one.neg

lemma add (hx : Limited x) (hy : Limited y) : Limited (x + y) :=
  modest_one_iff.mp (hx.modest_one.add hy.modest_one)

lemma sub (hx : Limited x) (hy : Limited y) : Limited (x - y) :=
  modest_one_iff.mp (hx.modest_one.sub hy.modest_one)

lemma max (hx : Limited x) (hy : Limited y) : Limited (max x y) :=
  modest_one_iff.mp (hx.modest_one.max hy.modest_one)

lemma min (hx : Limited x) (hy : Limited y) : Limited (min x y) :=
  modest_one_iff.mp (hx.modest_one.min hy.modest_one)

lemma mul (hx : Limited x) (hy : Limited y) : Limited (x * y) :=
  modest_one_iff.mp (hx.modest_one.mul_limited hy)

lemma pow (hx : Limited x) (n : ℕ) : Limited (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma sum (h : ∀ i ∈ s, Limited (f i)) : Limited (∑ i ∈ s, f i) :=
  modest_one_iff.mp (Modest.sum (fun i hi => (h i hi).modest_one))

lemma prod (h : ∀ i ∈ s, Limited (f i)) : Limited (∏ i ∈ s, f i) :=
  Finset.prod_induction _ Limited (fun _ _ => mul) one h

lemma sup' (hne : s.Nonempty) (h : ∀ i ∈ s, Limited (f i)) :
    Limited (s.sup' hne f) :=
  modest_one_iff.mp (Modest.sup' hne (fun i hi => (h i hi).modest_one))

end Limited


/-! ## One-sided little-o -/

namespace Minor

lemma nonneg (hx : Minor H x) : 0 ≤ H := by simpa using hx 0
lemma le (hx : Minor H x) : x ≤ H := by simpa using hx 1
lemma zero (hH : 0 ≤ H) : Minor H 0 := fun _ => by rw [mul_zero]; exact hH

lemma of_le (hx : Minor H x) (hy : y ≤ x) : Minor H y :=
  fun n => (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)).trans (hx n)

lemma of_nonpos (hH : 0 ≤ H) (hx : x ≤ 0) : Minor H x := (zero hH).of_le hx

lemma mono (hx : Minor H x) (h : H ≤ H') : Minor H' x := fun n => (hx n).trans h

lemma add (hx : Minor H x) (hy : Minor H y) : Minor H (x + y) := by
  intro n
  have a := hx (2 * n)
  have b := hy (2 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at a b
  rw [mul_add]
  linarith

lemma max (hx : Minor H x) (hy : Minor H y) : Minor H (max x y) := by
  rcases max_choice x y with h | h
  · rwa [h]
  · rwa [h]

lemma mul_limited (hx : Minor H x) (hy : Limited y) (hy0 : 0 ≤ y) :
    Minor H (x * y) := by
  obtain ⟨m, hm⟩ := hy
  rcases le_total x 0 with h | h
  · exact of_nonpos hx.nonneg (mul_nonpos_of_nonpos_of_nonneg h hy0)
  · intro n
    have e := hx (n * m)
    rw [Nat.cast_mul, mul_assoc, mul_comm (m : K) x] at e
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_abs_self y).trans hm) h) (Nat.cast_nonneg n)).trans e


lemma lt (hx : Minor H x) (hH : 0 < H) (n : ℕ) : n * x < H := by
  have h' := hx (2 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at h'
  linarith

lemma lt_ratCast_mul (hx : Minor H x) (hH : 0 < H) {q : ℚ} (hq : 0 < q) :
    x < (q : K) * H := by
  have hqK : 0 < (q : K) := by exact_mod_cast hq
  rw [mul_comm, ← div_lt_iff₀ hqK]
  have hl : Limited (q : K)⁻¹ := by simpa using (Limited.ratCast (K := K) (q⁻¹))
  simpa [div_eq_mul_inv] using (hx.mul_limited hl (inv_pos.mpr hqK).le).lt hH 1

lemma sum (hH : 0 ≤ H) (h : ∀ i ∈ s, Minor H (f i)) : Minor H (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Minor H) (fun _ _ => add) (zero hH) h

lemma trans (hx : Minor H (x - y)) (hy : Minor H (y - z)) : Minor H (x - z) := by
  simpa only [sub_add_sub_cancel] using hx.add hy

end Minor

lemma minor_iff (hH : 0 < H) : Minor H x ↔ ∀ q : ℚ, 0 < q → x < (q : K) * H := by
  refine ⟨fun hx _ => hx.lt_ratCast_mul hH, fun h n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hH.le
  · have h' := h ((n : ℚ)⁻¹) (inv_pos.mpr (by exact_mod_cast hn))
    rw [Rat.cast_inv, Rat.cast_natCast, lt_inv_mul_iff₀ (by exact_mod_cast hn)] at h'
    exact h'.le

lemma Limited.mul_minor (hx : Limited x) (hx0 : 0 ≤ x) (hy : Minor H y) :
    Minor H (x * y) := by
  rw [mul_comm]
  exact hy.mul_limited hx hx0

/-! ## Two-sided little-o -/

lemma Little.abs_minor (hx : Little H x) : Minor H |x| := hx
lemma Little.minor (hx : Little H x) : Minor H x := hx.abs_minor.of_le (le_abs_self x)

lemma Minor.little (hx : Minor H x) (hx0 : 0 ≤ x) : Little H x := by
  change Minor H |x|
  rwa [abs_of_nonneg hx0]

lemma Minor.little_max (hx : Minor H x) : Little H (Max.max x 0) :=
  (hx.max (.zero hx.nonneg)).little (le_max_right _ _)

lemma little_iff_minor : Little H x ↔ Minor H x ∧ Minor H (-x) :=
  ⟨fun h => ⟨h.minor, h.abs_minor.of_le (neg_le_abs x)⟩,
    fun h => h.1.max h.2⟩

lemma Limited.little (hx : Limited x) (hH : Unlimited H) : Little H x :=
  fun n => (hH.gt ((Limited.natCast n).mul hx.abs)).le

namespace Little

lemma nonneg (hx : Little H x) : 0 ≤ H := hx.minor.nonneg
lemma le (hx : Little H x) : |x| ≤ H := hx.abs_minor.le
lemma modest (hx : Little H x) : Modest H x := ⟨1, by simpa using hx.le⟩
lemma zero (hH : 0 ≤ H) : Little H 0 := (Minor.zero hH).little le_rfl

lemma of_abs_le (hx : Little H x) (hy : |y| ≤ |x|) : Little H y := hx.abs_minor.of_le hy

lemma of_le (hx : Little H x) (hy : 0 ≤ y) (hyx : y ≤ x) : Little H y :=
  (hx.minor.of_le hyx).little hy

lemma mono (hx : Little H x) (h : H ≤ H') : Little H' x := hx.abs_minor.mono h
lemma abs (hx : Little H x) : Little H |x| := hx.abs_minor.little (abs_nonneg x)
lemma neg (hx : Little H x) : Little H (-x) := hx.of_abs_le (abs_neg x).le

lemma add (hx : Little H x) (hy : Little H y) : Little H (x + y) :=
  (hx.abs_minor.add hy.abs_minor).of_le (abs_add_le x y)

lemma sub (hx : Little H x) (hy : Little H y) : Little H (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma mul_limited (hx : Little H x) (hy : Limited y) : Little H (x * y) := by
  change Minor H |x * y|
  rw [abs_mul]
  exact hx.abs_minor.mul_limited hy.abs (abs_nonneg y)

lemma max (hx : Little H x) (hy : Little H y) : Little H (max x y) := by
  rcases max_choice x y with h | h
  · rwa [h]
  · rwa [h]

lemma min (hx : Little H x) (hy : Little H y) : Little H (min x y) := by
  rcases min_choice x y with h | h
  · rwa [h]
  · rwa [h]

lemma tiny_div (hx : Little H x) : Tiny (x / H) := by
  rcases hx.nonneg.eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero zero_le_one
  · exact (little_iff_tiny_div h).mp hx

lemma sum (hH : 0 ≤ H) (h : ∀ i ∈ s, Little H (f i)) : Little H (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Little H) (fun _ _ => add) (zero hH) h


lemma trans_modest (hx : Little H x) (hy : Modest H' H) (hH' : 0 ≤ H') : Little H' x := by
  rcases hx.nonneg.eq_or_lt with h | h
  · have : x = 0 := abs_nonpos_iff.mp (hx.le.trans h.ge)
    rw [this]
    exact zero hH'
  · have hH'p : 0 < H' := hH'.lt_of_ne (by
      rintro rfl
      obtain ⟨n, hn⟩ := hy
      rw [abs_of_pos h, mul_zero] at hn
      exact h.not_ge hn)
    exact (little_iff_mk hH'p).mpr (((modest_iff_mk hH').mp hy).trans_lt
      ((little_iff_mk h).mp hx))

end Little

lemma Modest.trans_little (hx : Modest H x) (hy : Little H' H) : Little H' x := by
  obtain ⟨n, hn⟩ := hx
  apply (hy.mul_limited (Limited.natCast n)).of_abs_le
  rw [mul_comm H]
  exact hn.trans (le_abs_self _)

lemma Limited.mul_little (hx : Limited x) (hy : Little H y) : Little H (x * y) := by
  rw [mul_comm]; exact hy.mul_limited hx

lemma Little.limited (hx : Tiny x) : Limited x := modest_one_iff.mp hx.modest

lemma Modest.mul_tiny (hx : Modest H x) (hy : Tiny y) (hH : 0 ≤ H) : Little H (x * y) := by
  rcases hH.eq_or_lt with h | h
  · obtain ⟨n, hn⟩ := hx
    rw [← h, mul_zero, abs_nonpos_iff] at hn
    rw [hn, zero_mul]
    exact Little.zero hH
  · apply (little_iff_tiny_div h).mpr
    rw [mul_div_right_comm]
    exact hx.limited_div.mul_little hy

lemma Tiny.zero : Tiny (0 : K) := Little.zero zero_le_one

/-! ## Standard part -/

lemma Limited.mk_nonneg (h : Limited x) : 0 ≤ mk x := limited_iff_mk.mp h

lemma Limited.st_eq_zero_iff (h : Limited x) : st x = 0 ↔ Tiny x := by
  rw [st, stdPart_eq_zero, tiny_iff_mk, lt_iff_le_and_ne, and_iff_right h.mk_nonneg, ne_comm]

lemma Little.st_eq_zero (h : Tiny x) : st x = 0 := h.limited.st_eq_zero_iff.mpr h

lemma st_nonneg (hx : 0 ≤ x) : 0 ≤ st x := stdPart_nonneg hx

lemma st_nonpos (hx : x ≤ 0) : st x ≤ 0 := stdPart_nonpos hx

lemma Limited.st_le (hx : Limited x) (hy : Limited y) (h : x ≤ y) : st x ≤ st y :=
  stdPart_monotoneOn hx.mk_nonneg hy.mk_nonneg h

lemma Limited.lt (hx : Limited x) (hy : Limited y) (h : st x < st y) : x < y :=
  lt_of_not_ge (fun he => h.not_ge (hy.st_le hx he))

@[simp] lemma st_zero : st (0 : K) = 0 := stdPart_zero

@[simp] lemma st_one : st (1 : K) = 1 := stdPart_one

@[simp] lemma st_neg (x : K) : st (-x) = -st x := stdPart_neg x

@[simp] lemma st_abs (x : K) : st |x| = |st x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (st_nonneg h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (st_nonpos h), st_neg]

@[simp] lemma st_inv (x : K) : st x⁻¹ = (st x)⁻¹ := stdPart_inv x

@[simp] lemma st_natCast (n : ℕ) : st (n : K) = n := stdPart_natCast n

@[simp] lemma st_intCast (n : ℤ) : st (n : K) = n := stdPart_intCast n

@[simp] lemma st_ratCast (q : ℚ) : st (q : K) = q := stdPart_ratCast q

@[simp] lemma st_ofNat (n : ℕ) [n.AtLeastTwo] : st (ofNat(n) : K) = n := st_natCast n

lemma Limited.st_add (hx : Limited x) (hy : Limited y) : st (x + y) = st x + st y :=
  stdPart_add hx.mk_nonneg hy.mk_nonneg

lemma Limited.st_sub (hx : Limited x) (hy : Limited y) : st (x - y) = st x - st y :=
  stdPart_sub hx.mk_nonneg hy.mk_nonneg

lemma Limited.st_mul (hx : Limited x) (hy : Limited y) : st (x * y) = st x * st y :=
  stdPart_mul hx.mk_nonneg hy.mk_nonneg

lemma Limited.st_pow (hx : Limited x) (n : ℕ) : st (x ^ n) = (st x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, (hx.pow n).st_mul hx, ih]

lemma limited_of_st_ne (hx : st x ≠ 0) : Limited x := by
  have e : mk x = 0 := not_not.mp (stdPart_eq_zero.not.mp hx)
  exact limited_iff_mk.mpr e.ge

lemma limited_inv_of_st_ne (hx : st x ≠ 0) : Limited x⁻¹ :=
  limited_of_st_ne (by rwa [st_inv, ne_eq, inv_eq_zero])


lemma Limited.div (hx : Limited x) (hy : st y ≠ 0) : Limited (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul (limited_inv_of_st_ne hy)

lemma Limited.st_div (hx : Limited x) (hy : st y ≠ 0) : st (x / y) = st x / st y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, hx.st_mul (limited_inv_of_st_ne hy), st_inv]

lemma Limited.st_max (hx : Limited x) (hy : Limited y) :
    st (x ⊔ y) = st x ⊔ st y := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (hx.st_le hy h)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (hy.st_le hx h)]

lemma Limited.st_min (hx : Limited x) (hy : Limited y) :
    st (x ⊓ y) = st x ⊓ st y := by
  rcases le_total x y with h | h
  · rw [inf_eq_left.mpr h, inf_eq_left.mpr (hx.st_le hy h)]
  · rw [inf_eq_right.mpr h, inf_eq_right.mpr (hy.st_le hx h)]

lemma Limited.st_sum (h : ∀ i ∈ s, Limited (f i)) :
    st (∑ i ∈ s, f i) = ∑ i ∈ s, st (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, Limited (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, (h a (Finset.mem_insert_self ..)).st_add
        (Limited.sum hs), ih hs]


lemma Limited.st_sup' (hne : s.Nonempty) (h : ∀ i ∈ s, Limited (f i)) :
    st (s.sup' hne f) = s.sup' hne (fun i => st (f i)) := by
  apply le_antisymm
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hne f
    rw [he]
    exact Finset.le_sup' (f := fun i => st (f i)) hi
  · apply Finset.sup'_le
    exact fun i hi => (h i hi).st_le (Limited.sup' hne h) (Finset.le_sup' _ hi)

lemma Limited.st_le_iff (hx : Limited x) (hy : Limited y) :
    st x ≤ st y ↔ Minor 1 (x - y) := by
  rcases le_total x y with h | h
  · exact iff_of_true (hx.st_le hy h) (.of_nonpos zero_le_one (sub_nonpos.mpr h))
  · rw [← sub_nonpos, ← hx.st_sub hy,
        (show st (x - y) ≤ 0 ↔ st (x - y) = 0 from
          ⟨fun e => e.antisymm (st_nonneg (sub_nonneg.mpr h)), Eq.le⟩), (hx.sub hy).st_eq_zero_iff]
    exact ⟨Little.minor, fun e => e.little (sub_nonneg.mpr h)⟩

lemma Modest.st_div_le_iff (hx : Modest H x) (hy : Modest H y) (hH : 0 < H) :
    st (x / H) ≤ st (y / H) ↔ Minor H (x - y) := by
  rw [hx.limited_div.st_le_iff hy.limited_div, ← sub_div]
  simp only [Minor, ← mul_div_assoc, div_le_iff₀ hH, one_mul]

lemma Modest.st_div_eq_zero_iff (hx : Modest H x) (hH : 0 < H) :
    st (x / H) = 0 ↔ Little H x := by
  rw [hx.limited_div.st_eq_zero_iff, little_iff_tiny_div hH]


lemma Modest.st_div_nonpos_iff (hx : Modest H x) (hH : 0 < H) :
    st (x / H) ≤ 0 ↔ Minor H x := by
  simpa only [zero_div, st_zero, sub_zero] using hx.st_div_le_iff .zero hH

lemma Little.st_div_eq_zero (hx : Little H x) : st (x / H) = 0 :=
  hx.tiny_div.st_eq_zero

lemma Limited.st_lt_rat_iff (hx : Limited x) (q : ℚ) :
    st x < q ↔ ∃ r : ℚ, r < q ∧ x < r := by
  constructor
  · intro h
    obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn h
    exact ⟨r, by exact_mod_cast h₂, hx.lt (.ratCast r) (by rwa [st_ratCast])⟩
  · rintro ⟨r, hr, h⟩
    exact (hx.st_le (.ratCast r) h.le).trans_lt (by rw [st_ratCast]; exact_mod_cast hr)

lemma Limited.lt_st_rat_iff (hx : Limited x) (q : ℚ) :
    q < st x ↔ ∃ r : ℚ, q < r ∧ (r : K) < x := by
  constructor
  · intro h
    obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn h
    exact ⟨r, by exact_mod_cast h₁, (Limited.ratCast r).lt hx (by rwa [st_ratCast])⟩
  · rintro ⟨r, hr, h⟩
    exact lt_of_lt_of_le (by rw [st_ratCast]; exact_mod_cast hr) ((Limited.ratCast r).st_le hx h.le)

end OAI.NumberTheory.EffectiveVojta
