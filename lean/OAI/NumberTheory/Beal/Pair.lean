/-
The (4,4,4) case uses Mathlib.
-/
module
public import OAI.NumberTheory.Beal.ReducedPowers
public import OAI.NumberTheory.Beal.Cyclic.RationalBounds
public import OAI.NumberTheory.Beal.Cyclic.DegreeSix
public import OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
import OAI.NumberTheory.Beal.Pair.Height
import OAI.NumberTheory.Beal.Pair.Fifth
import OAI.NumberTheory.Beal.Pair.Rectangles
import Mathlib.NumberTheory.FLT.Four

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair
open Cyclic Ranges

variable {i j k x y z : ℕ}

/-! ## From the rectangle checker to all orderings -/

private theorem pos (h : 0 < x^i) (hi : 0 < i) : 0 < x := by
  by_contra! small
  rw [Nat.eq_zero_of_le_zero small, zero_pow hi.ne'] at h
  exact lt_irrefl _ h

private theorem liftPoint {Y Z : ℕ} (r : Rect i j k Y Z)
    (hi : 0 < i) (hj : ReducedExponent j) (hk : 0 < k)
    (h : PrimitiveSum (x^i) (y^j) (z^k))
    (orient : x^i = y^j + z^k → j ≠ 4)
    (hy : y^j < Y) (hz : z^k < Z) : False := by
  have j3 := hj.1
  have py := pos h.b_pos (by omega)
  have cop := (Nat.coprime_pow_left_iff (by omega : 0 < j) _ _).mp h.bc
  obtain ⟨t, ha, hs, he⟩ :
      ∃ t : ℤ, t.natAbs = y ∧ (j = 4 → 0 ≤ t) ∧
        ((↑(z^k) : ℤ) - t^j).natAbs = x^i := by
    rcases h.eqn with e | e | e
    · have jne := orient e
      have odd := (hj.2.resolve_right jne).odd_of_ne_two (by omega)
      refine ⟨-y, by omega, by omega, ?_⟩
      rw [odd.neg_pow, ← Int.natCast_pow]
      omega
    · refine ⟨y, rfl, by omega, ?_⟩
      rw [← Int.natCast_pow]
      omega
    · refine ⟨y, rfl, by omega, ?_⟩
      rw [← Int.natCast_pow]
      omega
  exact r (pos h.c_pos hk) hk.ne' hs (by rw [ha]; exact hy) hz
    ⟨by omega, by rw [ha]; exact cop.symm, x, pos h.a_pos hi, he⟩

private theorem liftFour {B : ℕ} (r : Rect i j k B B)
    (hi : 4 ≤ i) (ij : i ≤ j) (hj : ReducedExponent j) (hk : 0 < k)
    (h : PrimitiveSum (x^i) (y^j) (z^k))
    (hx : x^i < B) (hy : y^j < B) (hz : z^k < B) : False := by
  by_cases he : x^i = y^j + z^k ∧ j = 4
  · have : i = j := by omega
    subst i
    exact liftPoint r (by omega) hj hk h.bac (by have := h.c_pos; omega) hx hz
  · exact liftPoint r (by omega) hj hk h (by omega) hy hz

private theorem mem_exps {lo hi : ℕ} (h : ReducedExponent j) (j4 : 4 ≤ j)
    (hl : lo ≤ j) (hu : j ≤ hi) : j ∈ exps lo hi := by
  simp only [exps, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
  refine ⟨by omega, hl, ?_⟩
  rcases h.2 with p|e
  · simp only [Ne, ← Nat.dvd_iff_mod_eq_zero, Nat.dvd_prime p]
    omega
  · exact .inl (.inl (.inl e))

/-- Cap an exponent at `m`. With a height bound below `2^(m+1)`,
larger exponents can only occur with base one. -/
private theorem cap {m : ℕ} (pos : 0 < x)
    (bound : x^i < 2^(m+1)) : x^i = x^(min i m) := by
  rcases le_or_gt i m with h | h
  · rw [min_eq_left h]
  · have : x = 1 := by
      by_contra ne
      exact (not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
        (Nat.pow_le_pow_left (by omega) _))
    rw [this, one_pow, one_pow]

private theorem capReduced {m : ℕ} (hi : ReducedExponent i) (hm : ReducedExponent m) :
    ReducedExponent (min i m) := by
  rcases le_total i m with le | le
  · rwa [min_eq_left le]
  · rwa [min_eq_right le]

/-! ## Four or higher -/

-- Compare the permutations in `exclude333` in `OAI.NumberTheory.Beal.SmallSignatures`.
private theorem four : Exclude 4 4 4 := by
  intro x y z h
  have px := (pos h.a_pos (by decide)).ne'
  have py := (pos h.b_pos (by decide)).ne'
  have pz := (pos h.c_pos (by decide)).ne'
  rcases h.eqn with e|e|e
  · exact fermatLastTheoremFour y z x py pz px e.symm
  · exact fermatLastTheoremFour x z y px pz py e.symm
  · exact fermatLastTheoremFour x y z px py pz e.symm

private theorem allFour (rb : RationalBounds)
    (hi : ReducedExponent i) (hj : ReducedExponent j) (hk : ReducedExponent k)
    (i4 : 4 ≤ i) (ij : i ≤ j) (jk : j ≤ k) : Exclude i j k := by
  by_cases k4 : k = 4
  · rw [show i = 4 by omega, show j = 4 by omega, k4]
    exact four
  intro x y z h
  have px := pos h.a_pos (by omega)
  have py := pos h.b_pos (by omega)
  have pz := pos h.c_pos (by omega)
  have bounds := rb.c4_lt h ((Full.pow px _).mono i4)
    ((Full.pow py _).mono (by omega)) ((Full.pow pz _).mono (by omega))
  rw [max_lt_iff, max_lt_iff] at bounds
  rw [cap (m := 73) px bounds.1, cap (m := 73) py bounds.2.1,
    cap (m := 73) pz bounds.2.2] at h bounds
  have m : ReducedExponent 73 := ⟨by decide, .inl (by decide)⟩
  refine liftFour (rectFour ?_ ?_ ?_) (by omega) (by omega)
    (capReduced hj m) (by omega) h bounds.1 bounds.2.1 bounds.2.2
  · exact mem_exps (capReduced hi m) (by omega) (by omega) (by omega)
  · exact mem_exps (capReduced hj m) (by omega) (by omega) (by omega)
  · exact mem_exps (capReduced hk m) (by omega) (by omega) (by omega)

/-! ## Two fifth powers -/

private theorem twoFifth_sorted (d6 : DegreeSix) (d12 : DegreeTwelve)
    (h : PrimitiveSum (x^3) (y^5) (z^5)) (ord : z^5 ≤ y^5) : False := by
  have px := pos h.a_pos (by decide)
  have py := pos h.b_pos (by decide)
  have pz := pos h.c_pos (by decide)
  obtain ⟨by5, bz5⟩ := bound355 d6 d12 h (Full.pow px _) (Full.pow py _) (Full.pow pz _) ord
  have small : y + z < 6954^3 := by
    have : y < 316000000000 := lt_of_pow_lt_pow_left' 5 (by5.trans_le (by decide))
    have : z < 2^33 := lt_of_pow_lt_pow_left' 5 (bz5.trans_le (by decide))
    omega
  have X : (x : ℤ) ≠ 0 := by omega
  have Y : (y : ℤ) ≠ 0 := by omega
  have Z : (z : ℤ) ≠ 0 := by omega
  have cop : IsCoprime (y : ℤ) (z : ℤ) := by
    have c := h.bc
    rw [Nat.coprime_pow_left_iff (by decide), Nat.coprime_pow_right_iff (by decide)] at c
    exact Int.isCoprime_iff_nat_coprime.mpr c
  have odd : Odd (5 : ℕ) := ⟨2, rfl⟩
  rcases h.eqn with e|e|e
  · exact (not_le_of_gt small) (Fifth.lower Y Z X cop (by exact_mod_cast e.symm))
  · have := Fifth.lower Y (neg_ne_zero.mpr Z) X cop.neg_right (by
      rw [odd.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact_mod_cast e)
    omega
  · have := Fifth.lower Z (neg_ne_zero.mpr Y) X cop.symm.neg_right (by
      rw [odd.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact_mod_cast e)
    omega

private theorem twoFifth (d6 : DegreeSix) (d12 : DegreeTwelve) : Exclude 3 5 5 := by
  intro x y z h
  rcases le_total (z^5) (y^5) with ord | ord
  · exact twoFifth_sorted d6 d12 h ord
  · exact twoFifth_sorted d6 d12 h.acb ord

/-! ## Cube, fifth or higher, seventh or higher -/

private theorem red103 : ReducedExponent 103 := ⟨by decide, .inl (by decide)⟩

private theorem oneFifth (rb : RationalBounds) (d6 : DegreeSix)
    (hk : ReducedExponent k) (k7 : 7 ≤ k) : Exclude 3 5 k := by
  intro x y z h
  have fx := Full.pow (pos h.a_pos (by decide)) 3
  have fy := Full.pow (pos h.b_pos (by decide)) 5
  have pz := pos h.c_pos (by omega)
  have fz := (Full.pow pz _).mono k7
  have bounds : y^5 < 2^129 ∧ z^k < 2^99 ∨ y^5 < 2^75 ∧ z^k < 2^102 := by
    rcases le_total (z^k) (y^5) with ord | ord
    · exact .inl (bound357 rb d6 h fx fy fz ord)
    · rcases bound375 rb d6 h.acb fx fz fy ord with sm | pair
      · exact .inl ⟨by omega, sm⟩
      · exact .inr ⟨pair.2, pair.1⟩
  rw [cap (m := 103) pz (by omega : z^k < _)] at h bounds
  have kmem : min k 103 ∈ exps 7 103 :=
    mem_exps (capReduced hk red103) (by omega) (by omega) (by omega)
  have f : ReducedExponent 5 := ⟨by decide, .inl (by decide)⟩
  rcases bounds with b|b
  · exact liftPoint (rectFiveLarge kmem) (by decide) f (by omega) h (by omega) b.1 b.2
  · exact liftPoint (rectFiveSmall kmem) (by decide) f (by omega) h (by omega) b.1 b.2

private theorem twoSeven (rb : RationalBounds) (d6 : DegreeSix)
    (hj : ReducedExponent j) (hk : ReducedExponent k) (j7 : 7 ≤ j) (jk : j ≤ k) :
    Exclude 3 j k := by
  intro x y z h
  have fx := Full.pow (pos h.a_pos (by decide)) 3
  have py := pos h.b_pos (by omega)
  have pz := pos h.c_pos (by omega)
  have fy := (Full.pow py _).mono j7
  have fz := (Full.pow pz _).mono (j7.trans jk)
  have bounds : y^j < 2^102 ∧ z^k < 2^102 := by
    rcases le_total (z^k) (y^j) with ord | ord
    · have := bound375 rb d6 h fx fy (fz.mono (by decide)) ord
      omega
    · have := bound375 rb d6 h.acb fx fz (fy.mono (by decide)) ord
      omega
  rw [cap (m := 103) py (by omega : y^j < _),
      cap (m := 103) pz (by omega : z^k < _)] at h bounds
  refine liftPoint (rectSeven ?_ ?_) (by decide) (capReduced hj red103)
    (by omega) h (by omega) bounds.1 bounds.2
  · exact mem_exps (capReduced hj red103) (by omega) (by omega) (by omega)
  · exact mem_exps (capReduced hk red103) (by omega) (by omega) (by omega)

private theorem five_or_more (hj : ReducedExponent j) (j5 : 5 ≤ j) :
    j = 5 ∨ 7 ≤ j := by
  have p := hj.2.resolve_right (by omega)
  have odd := p.odd_of_ne_two (by omega)
  rcases odd with ⟨_,_⟩
  omega

/-- All reduced signatures with smallest exponent at least four
or middle exponent at least five. -/
public theorem exclude (rb : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)
    ⦃i j k : ℕ⦄ (hi : ReducedExponent i) (hj : ReducedExponent j) (hk : ReducedExponent k)
    (ij : i ≤ j) (jk : j ≤ k) (h : i ≥ 4 ∨ j ≥ 5) : Exclude i j k := by
  by_cases i4 : 4 ≤ i
  · exact allFour rb hi hj hk i4 ij jk
  have : i = 3 := by have := hi.1; omega
  subst i
  rcases five_or_more hj (by omega) with rfl | j7
  · rcases five_or_more hk jk with rfl | k7
    · exact twoFifth d6 d12
    · exact oneFifth rb d6 hk k7
  · exact twoSeven rb d6 hj hk j7 jk

end OAI.NumberTheory.Beal.Pair
