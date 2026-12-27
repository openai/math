module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Set

def Room (E : Set ℝ) (T C : ℝ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ u, |u-T| ≤ C*L ∧ Icc (u-L/2) (u+L/2) ⊆ E

namespace Room

lemma Ici (T : ℝ) : Room (Ici T) T 1 := by
  intro L hL
  refine ⟨T + L/2, abs_le.mpr ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
  change T ≤ x
  linarith [hx.1]

lemma Iic (T : ℝ) : Room (Iic T) T 1 := by
  intro L hL
  refine ⟨T - L/2, abs_le.mpr ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
  change x ≤ T
  linarith [hx.2]

variable {E E' : Set ℝ} {T C C' : ℝ}

lemma mono (h : Room E T C) (he : E ⊆ E') (hc : C ≤ C') : Room E' T C' := by
  intro L hL
  obtain ⟨u,hu,h'⟩ := h L hL
  exact ⟨u,hu.trans (mul_le_mul_of_nonneg_right hc (by linarith)), h'.trans he⟩

lemma univ (T : ℝ) : Room univ T 1 :=
  (Room.Ici T).mono (subset_univ _) le_rfl

lemma shift (h : Room E T C) (t : ℝ) :
    Room {x | x+t ∈ E} (T-t) C := by
  intro L hL
  obtain ⟨u,hu,h'⟩ := h L hL
  refine ⟨u-t, by simpa, fun x hx => h' ⟨?_, ?_⟩⟩
  · linarith [hx.1]
  · linarith [hx.2]


variable {n : ℕ}

/-- Bank of panel intervals. If `upper`, this gives room to the left of T
(i.e., T is an upper bound). -/
def bank (T : ℝ) (i : Fin n) (upper : Bool) : Set ℝ :=
  {x | (if upper then x ≤ T-1 else T+1 ≤ x) ∧ |T|/2 + 1 ≤ |x| ∧
    ∃ m : ℕ, m % n = i.val ∧ |x-T| ∈ Icc (16^m) (2*16^m)}

private lemma scale_gap {m k : ℕ} (h : m < k) : (16:ℝ) * 16^m ≤ 16^k := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) h

lemma bank_near {i : Fin n} {u : Bool} {x : ℝ} (hx : x ∈ bank T i u) :
    (if u then x ≤ T-1 else T+1 ≤ x) ∧ |T|/2 + 1 ≤ |x| := ⟨hx.1,hx.2.1⟩

lemma bank_sep {i j : Fin n} {u v : Bool} {x y : ℝ} (h : i ≠ j)
    (hx : x ∈ bank T i u) (hy : y ∈ bank T j v) :
    1 ≤ |x-y| := by
  obtain ⟨-, -, m, hm, xm, mx⟩ := hx
  obtain ⟨-, -, k, hk, yk, ky⟩ := hy
  rcases lt_trichotomy m k with hmk | rfl | hkm
  · rw [abs_sub_comm]
    linarith [scale_gap hmk, one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n := m),
      abs_sub_le y x T]
  · exact False.elim (h (Fin.ext (hm.symm.trans hk)))
  · linarith [scale_gap hkm, one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n := k),
      abs_sub_le x y T]

private lemma base_scale (i : Fin n) {L : ℝ} (hL : 1 ≤ L) :
    ∃ m : ℕ, m % n = i.val ∧ L ≤ (16:ℝ)^m ∧ (16:ℝ)^m ≤ 16^n * 16^n * L := by
  have hn : 0 < n := Nat.zero_le _ |>.trans_lt i.isLt
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hL
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 16) hn.ne')
  refine ⟨i.val + n*(k+1), ?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  · rw [← pow_mul] at hk'
    exact hk'.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [pow_add, pow_mul, pow_succ', ← mul_assoc]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) i.isLt.le)
        (pow_nonneg (by norm_num) _))
      hk (pow_nonneg (pow_nonneg (by norm_num) _) _)
      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))

def bankConst (n : ℕ) : ℝ := 2 * (16^n * (16^n * 16^n))

lemma bankConst_ge (n : ℕ) : 1 ≤ bankConst n := by
  have h : (1:ℝ) ≤ 16^n := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le h (one_le_mul_of_one_le_of_one_le h h))

private lemma good_scale (T : ℝ) (i : Fin n) {L : ℝ} (hL : 1 ≤ L) :
    ∃ m : ℕ, m % n = i.val ∧ L ≤ (16:ℝ)^m ∧ 2 * 16^m ≤ bankConst n * L ∧
      (∀ x, |x-T| ∈ Icc (16^m) (2*16^m) → |T|/2 + 1 ≤ |x|) := by
  obtain ⟨m,hm,hml,hmb⟩ := base_scale i hL
  have hn : 0 < n := Nat.zero_le _ |>.trans_lt i.isLt
  have hmn := scale_gap (show m < n+m by omega)
  have hu : 2 * 16^(n+m) ≤ bankConst n * L := by
    rw [pow_add, bankConst, mul_assoc, mul_assoc (16 ^ n : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmb (pow_nonneg (by norm_num) _)) (by norm_num)
  by_cases h : 6 * 16^m ≤ |T|
  · refine ⟨m,hm,hml,by linarith, fun x hx => ?_⟩
    linarith [hx.2, show |T| ≤ |x - T| + |x| from
      (by simpa [abs_sub_comm T x] using abs_sub_le T x 0)]
  · refine ⟨n+m,by simpa using hm,by linarith,hu, fun x hx => ?_⟩
    linarith [hx.1, show |x - T| ≤ |x| + |T| from (by simpa using abs_sub_le x 0 T)]

lemma room_bank (T : ℝ) (i : Fin n) (upper : Bool) :
    Room (bank T i upper) T (bankConst n) := by
  intro L hL
  obtain ⟨m,hm,hml,hmb,g⟩ := good_scale T i hL
  cases upper
  · refine ⟨T + 3 * 16^m / 2, abs_le.mpr ⟨by linarith, by linarith⟩,
      fun x ⟨hx,hx'⟩ => ?_⟩
    have h : |x-T| ∈ Icc (16^m) (2*16^m) := by
      rw [abs_of_nonneg (by linarith : 0 ≤ x-T)]
      exact ⟨by linarith, by linarith⟩
    exact ⟨show T+1 ≤ x by linarith, g x h, m, hm, h⟩
  · refine ⟨T - 3 * 16^m / 2, abs_le.mpr ⟨by linarith, by linarith⟩,
      fun x ⟨hx,hx'⟩ => ?_⟩
    have h : |x-T| ∈ Icc (16^m) (2*16^m) := by
      rw [abs_of_nonpos (by linarith : x-T ≤ 0)]
      exact ⟨by linarith, by linarith⟩
    exact ⟨show x ≤ T-1 by linarith, g x h, m, hm, h⟩

end Room
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
