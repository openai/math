module

public import OAI.Geometry.Langlands.EF.Precision
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Elementary lemmas on precision
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

variable {p q : ℤ} {x y : ℚ} {ι : Type*}

namespace Grain

theorem zero (p : ℤ) : Grain p 0 := ⟨0, by simp⟩
theorem intCast (n : ℤ) : Grain 0 n := ⟨n, by simp⟩
theorem pow_two (p : ℤ) : Grain p (2 ^ p) := ⟨1, by simp⟩

theorem mono (hx : Grain p x) (hp : q ≤ p) : Grain q x := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨2 ^ (p - q).toNat * a, ?_⟩
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hp), ← mul_assoc,
    ← zpow_add₀ (by decide), add_sub_cancel]

theorem neg (hx : Grain p x) : Grain p (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by simp⟩

theorem add (hx : Grain p x) (hy : Grain p y) : Grain p (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by rw [Int.cast_add, mul_add]⟩

theorem sub (hx : Grain p x) (hy : Grain p y) : Grain p (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : Grain p x) (hy : Grain q y) : Grain (p + q) (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by rw [mul_mul_mul_comm, Int.cast_mul, zpow_add₀ (by decide)]⟩

theorem sum {s : Finset ι} {x : ι → ℚ} (h : ∀ i ∈ s, Grain p (x i)) :
    Grain p (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]; exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem finsum [Finite ι] {x : ι → ℚ} (h : ∀ i, Grain p (x i)) :
    Grain p (∑ᶠ i, x i) := by
  cases nonempty_fintype ι
  rw [finsum_eq_sum_of_fintype]
  exact sum fun i _ => h i

end Grain

namespace Tame

theorem zero (p : ℤ) : Tame p 0 :=
  ⟨.zero _, by simpa using (zpow_nonneg (by decide : 0 ≤ (2 : ℚ)) p)⟩

theorem mono (hx : Tame p x) (hp : p ≤ q) : Tame q x :=
  ⟨hx.1.mono (neg_le_neg hp), hx.2.trans (zpow_le_zpow_right₀ (by decide) hp)⟩

theorem neg (hx : Tame p x) : Tame p (-x) :=
  ⟨hx.1.neg, (abs_neg x).trans_le hx.2⟩

theorem intCast {n : ℤ} (hp : 0 ≤ p) (h : |(n : ℚ)| ≤ 2 ^ p) : Tame p n :=
  ⟨(Grain.intCast n).mono (neg_nonpos_of_nonneg hp), h⟩

theorem pow_two (h : |q| ≤ p) : Tame p (2 ^ q) :=
  ⟨(Grain.pow_two _).mono (abs_le.mp h).1, by
    rw [abs_of_nonneg (zpow_nonneg (by decide) _)]
    exact zpow_le_zpow_right₀ (by decide) (abs_le.mp h).2⟩

theorem mul (hx : Tame p x) (hy : Tame q y) : Tame (p + q) (x * y) := by
  refine ⟨by rw [neg_add]; exact hx.1.mul hy.1, ?_⟩
  rw [abs_mul, zpow_add₀ (by decide)]
  exact mul_le_mul hx.2 hy.2 (abs_nonneg _) (zpow_nonneg (by decide) _)

theorem add (hx : Tame p x) (hy : Tame p y) : Tame (p + 1) (x + y) := by
  refine ⟨(hx.1.add hy.1).mono (by omega), ?_⟩
  rw [zpow_add₀ (by decide), zpow_one, mul_two]
  exact (abs_add_le ..).trans (add_le_add hx.2 hy.2)

theorem sum {s : Finset ι} {x : ι → ℚ} (h : ∀ i ∈ s, Tame p (x i))
    (m : ℕ) (hm : s.card ≤ 2 ^ m) :
    Tame (p + m) (∑ i ∈ s, x i) := by
  refine ⟨(Grain.sum fun i hi => (h i hi).1).mono (by omega), ?_⟩
  calc
    _ ≤ ∑ i ∈ s, |x i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ s, (2 : ℚ) ^ p := Finset.sum_le_sum fun i hi => (h i hi).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, zpow_add₀ (by decide), mul_comm, zpow_natCast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (zpow_nonneg (by decide) _)

theorem finsum [Finite ι] {x : ι → ℚ} (h : ∀ i, Tame p (x i))
    (m : ℕ) (hm : Nat.card ι ≤ 2 ^ m) : Tame (p + m) (∑ᶠ i, x i) := by
  cases nonempty_fintype ι
  rw [finsum_eq_sum_of_fintype]
  exact sum (fun i _ => h i) m (by simpa [Nat.card_eq_fintype_card] using hm)

end Tame

namespace Noise

theorem of_high (h : Grain p x) : Noise p x :=
  ⟨_, h, by rw [sub_self, abs_zero]; exact zpow_nonneg (by decide) _⟩

theorem of_low (h : |x| ≤ 2 ^ (-p)) : Noise p x :=
  ⟨_, .zero p, by rwa [sub_zero]⟩

theorem zero (p : ℤ) : Noise p 0 := of_high (.zero p)

theorem mono (hx : Noise p x) (hp : q ≤ p) : Noise q x := by
  obtain ⟨a, ha, h⟩ := hx
  exact ⟨a, ha.mono hp, h.trans (zpow_le_zpow_right₀ (by decide) (neg_le_neg hp))⟩

theorem neg (hx : Noise p x) : Noise p (-x) := by
  obtain ⟨a, ha, h⟩ := hx
  exact ⟨_, ha.neg, by rwa [← neg_sub', abs_neg]⟩

theorem add (hx : Noise p x) (hy : Noise p y) : Noise (p - 1) (x + y) := by
  obtain ⟨a, ha, h⟩ := hx
  obtain ⟨b, hb, k⟩ := hy
  refine ⟨_, (ha.add hb).mono (by omega), ?_⟩
  rw [add_sub_add_comm, show -(p - 1) = -p + 1 by omega, zpow_add₀ (by decide), zpow_one, mul_two]
  exact (abs_add_le ..).trans (add_le_add h k)

theorem mul (hx : Noise p x) (hy : Tame q y) : Noise (p - q) (x * y) := by
  obtain ⟨a, ha, h⟩ := hx
  refine ⟨a * y, ha.mul hy.1, ?_⟩
  rw [← sub_mul, abs_mul, show -(p - q) = -p + q by omega, zpow_add₀ (by decide)]
  exact mul_le_mul h hy.2 (abs_nonneg _) (zpow_nonneg (by decide) _)

theorem sum {s : Finset ι} {x : ι → ℚ} (h : ∀ i ∈ s, Noise p (x i))
    (m : ℕ) (hm : s.card ≤ 2 ^ m) :
    Noise (p - m) (∑ i ∈ s, x i) := by
  choose! a ha he using h
  refine ⟨_, (Grain.sum ha).mono (by omega), ?_⟩
  rw [← Finset.sum_sub_distrib, show -(p - m) = -p + m by omega]
  calc
    _ ≤ ∑ i ∈ s, |x i - a i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ s, (2 : ℚ) ^ (-p) := Finset.sum_le_sum he
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, zpow_add₀ (by decide), mul_comm, zpow_natCast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (zpow_nonneg (by decide) _)

theorem finsum [Finite ι] {x : ι → ℚ} (h : ∀ i, Noise p (x i))
    (m : ℕ) (hm : Nat.card ι ≤ 2 ^ m) :
    Noise (p - m) (∑ᶠ i, x i) := by
  cases nonempty_fintype ι
  rw [finsum_eq_sum_of_fintype]
  exact sum (fun i _ => h i) m (by simpa [Nat.card_eq_fintype_card] using hm)

end Noise

end OAI.Geometry.Langlands.EF
