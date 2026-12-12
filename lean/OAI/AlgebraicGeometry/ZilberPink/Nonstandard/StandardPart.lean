/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.Real.Hyperreal
Copyright (c) 2019 Abhimanyu Pallavi Sudhir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhimanyu Pallavi Sudhir, Violeta Hernández Palacios
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.LimitedBounds

/-!
# The standard part
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open ArchimedeanClass

section
variable [M : World] [Arith M] {x y z : ★ ℝ}

theorem Limited.st_mono (hx : Limited x) (hy : Limited y) (h : x ≤ y) : st x ≤ st y :=
  stdPart_monotoneOn (limited_iff_mk.mp hx) (limited_iff_mk.mp hy) h

theorem Limited.lt_of_st_lt (hx : Limited x) (hy : Limited y) (h : st x < st y) : x < y :=
  lt_of_not_ge fun le => (hy.st_mono hx le).not_gt h

theorem Limited.st_zero_iff (hx : Limited x) : st x = 0 ↔ Tiny x := by
  rw [st, stdPart_eq_zero, tiny_iff_mk, ne_comm]
  exact (lt_iff_le_and_ne.trans (and_iff_right (limited_iff_mk.mp hx))).symm

theorem Tiny.st_zero (hx : Tiny x) : st x = 0 :=
  hx.limited.st_zero_iff.mpr hx

theorem limited_of_st_ne_zero (h : st x ≠ 0) : Limited x := by
  rw [st, Ne, stdPart_eq_zero, not_ne_iff] at h
  exact limited_iff_mk.mpr h.ge

theorem not_tiny_of_st_ne_zero (h : st x ≠ 0) : ¬ Tiny x :=
  fun hx => h hx.st_zero

theorem st_nonneg (hx : 0 ≤ x) : 0 ≤ st x := stdPart_nonneg hx

@[simp] theorem st_zero : st 0 = 0 := stdPart_zero

@[simp] theorem st_one : st 1 = 1 := stdPart_one

theorem pos_of_st_pos (hx : 0 < st x) : 0 < x :=
  Limited.zero.lt_of_st_lt (limited_of_st_ne_zero hx.ne') (st_zero.trans_lt hx)

@[simp] theorem st_natCast (n : ℕ) : st n = n :=
  stdPart_natCast n

@[simp] theorem st_intCast (n : ℤ) : st n = n :=
  stdPart_intCast n

@[simp] theorem st_ratCast (q : ℚ) : st q = q :=
  stdPart_ratCast q

@[simp] theorem st_ofNat (n : ℕ) [n.AtLeastTwo] : st (ofNat(n)) = ofNat(n) :=
  st_natCast n

@[simp] theorem st_map_real (f : ℝ →+*o ★ ℝ) (x : ℝ) : st (f x) = x :=
  stdPart_map_real f x

@[simp] theorem st_neg (x : ★ ℝ) : st (-x) = -st x :=
  stdPart_neg x

@[simp] theorem st_inv (x : ★ ℝ) : st x⁻¹ = (st x)⁻¹ :=
  stdPart_inv x

@[simp] theorem st_abs (x : ★ ℝ) : st |x| = |st x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (st_nonneg h)]
  · rw [abs_of_nonpos h, st_neg, abs_of_nonpos (show st x ≤ 0 from stdPart_nonpos h)]

theorem Limited.st_add (hx : Limited x) (hy : Limited y) : st (x + y) = st x + st y :=
  stdPart_add (limited_iff_mk.mp hx) (limited_iff_mk.mp hy)

theorem Limited.st_sub (hx : Limited x) (hy : Limited y) : st (x - y) = st x - st y :=
  stdPart_sub (limited_iff_mk.mp hx) (limited_iff_mk.mp hy)

theorem Limited.st_mul (hx : Limited x) (hy : Limited y) : st (x * y) = st x * st y :=
  stdPart_mul (limited_iff_mk.mp hx) (limited_iff_mk.mp hy)

theorem Limited.st_div (hx : Limited x) (hy : ¬ Tiny y) : st (x / y) = st x / st y := by
  rw [div_eq_mul_inv, hx.st_mul (limited_inv hy), st_inv, div_eq_mul_inv]

theorem Limited.st_pow (hx : Limited x) (n : ℕ) : st (x ^ n) = st x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, (hx.pow n).st_mul hx, ih, pow_succ]

theorem Limited.st_sum {ι : Type*} {s : Finset ι} {f : ι → ★ ℝ}
    (h : ∀ i ∈ s, Limited (f i)) :
    st (∑ i ∈ s, f i) = ∑ i ∈ s, st (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.1.st_add (Limited.sum h.2), ih h.2]

theorem Limited.st_max (hx : Limited x) (hy : Limited y) : st (max x y) = max (st x) (st y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hx.st_mono hy h)]
  · rw [max_eq_left h, max_eq_left (hy.st_mono hx h)]

theorem st_eq_iff_tiny_sub (hx : Limited x) (hy : Limited y) : st x = st y ↔ Tiny (x - y) := by
  rw [← (hx.sub hy).st_zero_iff, hx.st_sub hy, sub_eq_zero]

theorem st_spec (x : ★ ℝ) (r : ℝ) :
    Limited x ∧ st x = r ↔
      (∀ p : ℚ, (p : ℝ) < r → p ≤ x) ∧
      (∀ q : ℚ, r < q → x ≤ q) := by
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨fun p hp => ((Limited.ratCast p).lt_of_st_lt hx (by simpa using hp)).le,
      fun q hq => (hx.lt_of_st_lt (Limited.ratCast q) (by simpa using hq)).le⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨p,hp⟩ := exists_rat_lt r
    obtain ⟨q,hq⟩ := exists_rat_gt r
    have hx := (Limited.ratCast p).between (Limited.ratCast q) (hl p hp) (hu q hq)
    refine ⟨hx, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn h
      exact ha.not_ge (by simpa using (Limited.ratCast a).st_mono hx (hl a ha'))
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn h
      exact ha'.not_ge (by simpa using hx.st_mono (Limited.ratCast a) (hu a ha))

theorem exists_st (r : ℝ) : ∃ x, Limited x ∧ st x = r := by
  let l : {p : ℚ // (p : ℝ) < r} → ★ ℝ := fun i => i.val
  let u : {q : ℚ // r < q} → ★ ℝ := fun i => i.val
  have h (i j) : l i < u j := Rat.cast_lt.mpr (Rat.cast_lt.mp (i.property.trans j.property))
  obtain ⟨x,hl,hu⟩ := interpolate_countable h
  exact ⟨x,(st_spec ..).mpr ⟨fun p hp => (hl ⟨p,hp⟩).le, fun q hq => (hu ⟨q,hq⟩).le⟩⟩

end

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
