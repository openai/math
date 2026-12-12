module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Order.Fin.Basic

/-!
A fine mesh on a logarithmic circle, used to realize approximate periodic partitions. In
preparation for trimming every lifted cell, we choose the cuts so as to disperse the boundary
losses for any translation of a given separated sample (here, shifted logarithms of primes).
This is a slight variant of the randomized cut perturbation in the manuscript. Only the lifts
of the cells have to be "random," and we can realize the bounds via exponential moments.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset

noncomputable section

@[expose] public section

/-- A near-uniform mesh on `[0, B]`. -/
structure Mesh (B : ℝ) (N : ℕ) where
  period_pos : 0 < B
  size_pos : 0 < N
  cut : ℕ → ℝ
  zero : cut 0 = 0
  last : cut N = B
  mono : Monotone cut
  width (i : Fin N) : cut (i.val + 1) - cut i.val ∈ Set.Icc (B / N / 2) (2 * (B / N))

namespace Mesh

variable {B : ℝ} {N : ℕ} (g : Mesh B N)

def left (i : Fin N) (k : ℤ) : ℝ := g.cut i.val + k * B

def right (i : Fin N) (k : ℤ) : ℝ := g.cut (i.val + 1) + k * B

theorem bounds (i : Fin N) (k : ℤ) :
    k * B ≤ g.left i k ∧ g.right i k ≤ k * B + B := by
  constructor
  · have : 0 ≤ g.cut i := g.zero ▸ g.mono (Nat.zero_le _)
    exact le_add_of_nonneg_left this
  · unfold right
    rw [add_comm _ B]
    exact add_le_add_left ((g.mono i.isLt).trans_eq g.last) _

theorem length (i : Fin N) (k : ℤ) :
    g.right i k - g.left i k ∈ Set.Icc (B / N / 2) (2 * (B / N)) := by
  simpa [left, right] using g.width i

private theorem ordered {k l : ℤ} (i j : Fin N) (h : k < l) :
    g.right i k ≤ g.left j l := by
  have : k * B + B ≤ l * B := by
    rw [← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ g.period_pos.le
    exact_mod_cast Int.add_one_le_iff.mpr h
  exact ((g.bounds i k).2.trans this).trans (g.bounds j l).1

theorem separated {i j : Fin N} (hne : i ≠ j) (k l : ℤ) :
    g.right i k ≤ g.left j l ∨ g.right j l ≤ g.left i k := by
  rcases lt_trichotomy k l with h | rfl | h
  · left; exact g.ordered _ _ h
  · rcases lt_or_gt_of_ne hne with h | h
    · left; exact add_le_add_left (g.mono h) _
    · right; exact add_le_add_left (g.mono h) _
  · right; exact g.ordered _ _ h

theorem right_eq_left (i : Fin N) (k : ℤ) :
    ∃ j l, (l = k ∨ l = k + 1) ∧ g.right i k = g.left j l := by
  rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
  · exact ⟨⟨_, h⟩, k, Or.inl rfl, rfl⟩
  · refine ⟨⟨0, g.size_pos⟩, k + 1, Or.inr rfl, ?_⟩
    simp [left, right, h, g.last, g.zero]
    ring

/-- Every real number lies in some lifted cell. -/
theorem cover (x : ℝ) : ∃ i k, g.left i k ≤ x ∧ x ≤ g.right i k := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico g.period_pos x 0
  rw [zero_add, zsmul_eq_mul] at hk
  -- Find first right endpoint after x.
  have H : ∃ n, x - k * B < g.cut n := ⟨N, by rw [g.last]; exact hk.2⟩
  have hright := Nat.find_spec H
  have hle : Nat.find H ≤ N := Nat.find_min' H (show x - k * B < g.cut N by
    rw [g.last]; exact hk.2)
  rcases Nat.eq_zero_or_pos (Nat.find H) with h | h
  · rw [h, g.zero] at hright
    exact False.elim (not_lt_of_ge hk.1 hright)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hleft := Nat.find_min H (m := i) (by omega)
    rw [hi] at hright hle
    exact ⟨⟨i, hle⟩, k, le_sub_iff_add_le.mp (not_lt.mp hleft),
      sub_le_iff_le_add.mp hright.le⟩

end Mesh

end

private theorem avoid {ι : Type*} (I : Finset ι) (f : ι → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Set.Icc a (a + I.card * (3 * r)), ∀ i ∈ I, r < |x - f i| := by
  by_contra! h
  have h' (n : ℕ) : ∃ i ∈ I, n ≤ I.card → |a + n * (3 * r) - f i| ≤ r := by
    let j := min n I.card
    obtain ⟨i, hi, hij⟩ := h (a + j * (3 * r)) (by
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (min_le_right ..)) (by positivity)) _)
    refine ⟨i, hi, fun hn ↦ ?_⟩
    rwa [show j = n from min_eq_left hn] at hij
  choose k hk hk' using h'
  obtain ⟨n, hn, m, hm, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show I.card < (range (I.card + 1)).card by simp)
    (f := k) (fun j _ ↦ hk j)
  wlog hnm : n < m generalizing n m
  · exact this m hm n hn hne.symm he.symm ((not_lt.mp hnm).lt_of_ne hne.symm)
  have hu : n + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
  have hnk := (abs_le.mp (hk' n (Nat.le_of_lt_succ (mem_range.mp hn)))).1
  have hmk := (abs_le.mp (hk' m (Nat.le_of_lt_succ (mem_range.mp hm)))).2
  rw [he] at hnk
  linarith [mul_le_mul_of_nonneg_right hu hr.le]

variable {B : ℝ} {N : ℕ}

/-- All but the last cell have the same width `d`. -/
private theorem fixedWidthMesh (hB : 0 < B) (hN : 0 < N) (d : ℝ)
    (hd : B / N / 2 ≤ d) (hdef : B - B / N ≤ N * d) (hd' : d ≤ B / N) :
    ∃ g : Mesh B N, ∀ i : Fin N, g.cut i = i.val * d := by
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ B / N / 2).trans hd
  have hNd : N * d ≤ B := (le_div_iff₀' (by positivity : 0 < (N : ℝ))).mp hd'
  let cut : ℕ → ℝ := fun i ↦ if i < N then i * d else B
  refine ⟨⟨hB, hN, cut, by simp [cut, hN], by simp [cut], ?_, ?_⟩,
    fun i ↦ ite_eq_left i.isLt⟩
  · intro i j hij
    unfold cut
    split_ifs with hi hj hj
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd0
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hd0).trans hNd
    · omega
    · exact le_rfl
  · intro i
    have : cut i = i.val * d := ite_eq_left i.isLt
    rw [this]
    rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
    · have : cut (i.val + 1) = (i.val + 1) * d := by simp [cut, h]
      rw [this]; constructor <;> linarith
    · rw [h, show cut N = B by simp [cut]]
      have he : (i.val : ℝ) = N - 1 := eq_sub_of_add_eq (by exact_mod_cast h)
      rw [he]
      constructor <;> linarith

/-- Every translate has at most one sample within `3 * δ` of a left endpoint in a
fixed period. -/
@[expose] public def Mesh.Disperses {ι : Type*} (g : Mesh B N)
    (P : Finset ι) (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), ∀ p ∈ P, ∀ q ∈ P, ∀ i j,
    |x p + t - g.left i k| ≤ 3 * δ → |x q + t - g.left j k| ≤ 3 * δ → p = q

/-- Disperse trim losses deterministically. Choose a common step `d` avoiding
`n * d ≈ x p - x q` for `0 < n < N`. Then on the copy of the mesh in any fixed
period, two near hits on distinct left endpoints are impossible for any translate.
Two near hits on the same endpoint are excluded by sample spacing alone. -/
public theorem exists_dispersing_mesh {ι : Type*} (hB : 0 < B) (hN : 0 < N)
    (P : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 6 * δ < |x p - x q|)
    (hroom : (N * (P.card * P.card) : ℝ) * (18 * δ) ≤ (B / N / 2) / N) :
    ∃ g : Mesh B N, g.Disperses P x δ := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨d, ⟨hlo, hhi⟩, hd⟩ := avoid ((range N) ×ˢ (P ×ˢ P))
    (fun j ↦ (x j.2.1 - x j.2.2) / j.1)
    (B / N - B / N / 2 / N) (by positivity : 0 < 6 * δ)
  have hn0 : 0 < (N : ℝ) := by positivity
  have hlo' : B / N / 2 ≤ d := by
    linarith only [hlo, div_le_self (by positivity : 0 ≤ B / N / 2) hn]
  have hdef : B - B / N ≤ N * d := by
    have : (N : ℝ) * (B / N - B / N / 2 / N) = B - B / N / 2 := by field_simp
    linarith only [this, mul_le_mul_of_nonneg_left hlo hn0.le,
      show 0 ≤ B / N by positivity]
  have hhi' : d ≤ B / N := by
    simp only [card_product, card_range, Nat.cast_mul] at hhi
    linarith only [hhi, hroom]
  obtain ⟨g, hg⟩ := fixedWidthMesh hB hN d hlo' hdef hhi'
  refine ⟨g, ?_⟩
  intro t k p hp q hq i j hpi hqj
  obtain rfl | hne := eq_or_ne i j
  · by_contra h
    apply not_le.mpr (hspace p hp q hq h)
    rw [abs_le]
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp hpi
    obtain ⟨hq₁, hq₂⟩ := abs_le.mp hqj
    constructor <;> linarith
  wlog hji : j < i generalizing p q i j
  · exact (this q hq p hp j i hqj hpi hne.symm ((not_lt.mp hji).lt_of_ne hne)).symm
  let n := i.val - j.val
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have he : (n : ℝ) = i.val - (j.val : ℝ) := Nat.cast_sub (show j.val ≤ i.val from hji.le)
  have hnear : |(n : ℝ) * d - (x p - x q)| ≤ 6 * δ := by
    rw [he, abs_le]
    simp only [Mesh.left, hg, abs_le] at hpi hqj
    constructor <;> linarith only [hpi.1, hpi.2, hqj.1, hqj.2]
  have havoid : 6 * δ < |d - (x p - x q) / n| :=
    hd (n, p, q) (mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_product.mpr ⟨hp, hq⟩⟩)
  exfalso
  apply not_le.mpr havoid
  rw [← mul_div_cancel_left₀ d hn'.ne', ← sub_div, abs_div, abs_of_pos hn']
  exact (div_le_self (abs_nonneg _) hn1).trans hnear

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
