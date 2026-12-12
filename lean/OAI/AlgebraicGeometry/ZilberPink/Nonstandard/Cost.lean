/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Algebra.Order.Field.Basic
Copyright (c) 2014 Robert Y. Lewis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Y. Lewis, Leonardo de Moura, Mario Carneiro, Floris van Doorn
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Exponential

/-!
# Exponent estimates
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open RealAPI

variable {a b : ℝ}

private theorem approx_mul {c : ℝ} (h : a * b < c) :
    ∃ r : ℚ, a < r ∧ r * b < c := by
  rcases lt_or_ge 0 b with hb | hb
  · obtain ⟨r, h1, h2⟩ := exists_rat_btwn ((lt_div_iff₀ hb).mpr h)
    exact ⟨r, h1, (lt_div_iff₀ hb).mp h2⟩
  · obtain ⟨r, hr⟩ := exists_rat_gt a
    exact ⟨r, hr, (mul_le_mul_of_nonpos_right hr.le hb).trans_lt h⟩

variable [M : World] {u v x y : ★ ℝ}

protected theorem Cost.mono (hx : Cost u a x) (h : a ≤ b) : Cost u b x :=
  fun q hq => hx q (h.trans_lt hq)

variable [Arith M]

protected theorem Cost.of_le (hy : Cost u a y) (h : x ≤ y) : Cost u a x :=
  fun q hq => h.trans (hy q hq)

protected theorem Cost.max (hx : Cost u a x) (hy : Cost u a y) : Cost u a (max x y) :=
  fun q hq => max_le (hx q hq) (hy q hq)

protected theorem Cost.zero (hu : Huge u) : Cost u a 0 :=
  fun _ _ => rpow_nonneg hu.nonneg _

theorem Cost.lt_rat (hx : Cost u a x) (hu : Huge u) {q : ℚ} (hq : a < q) :
    x < u ^ (q : ★ ℝ) := by
  obtain ⟨r, hr, hrq⟩ := exists_rat_btwn hq
  exact (hx r hr).trans_lt
    (rpow_lt_rpow_of_exponent_lt hu.one_lt (Rat.cast_lt.mpr (Rat.cast_lt.mp hrq)))

theorem Cost.lt_rpow (hx : Cost u a x) (hu : Huge u) (hy : Limited y) (h : a < st y) :
    x < u ^ y := by
  obtain ⟨r, hr, hry⟩ := exists_rat_btwn h
  exact (hx r hr).trans_lt (rpow_lt_rpow_of_exponent_lt hu.one_lt
    ((Limited.ratCast r).lt_of_st_lt hy (by simpa)))

theorem Limited.cost_rpow (hx : Limited x) (hu : Huge u) : Cost u (st x) (u ^ x) :=
  fun q hq => rpow_le_rpow_of_exponent_le hu.one_le
    (hx.lt_of_st_lt (Limited.ratCast q) (by simpa)).le

theorem cost_rpow_rat (hu : Huge u) (q : ℚ) : Cost u q (u ^ (q : ★ ℝ)) := by
  simpa using (Limited.ratCast q).cost_rpow hu

theorem cost_pow (hu : Huge u) (n : ℕ) : Cost u n (u ^ n) := by
  simpa [rpow_natCast] using (Limited.natCast n).cost_rpow hu

theorem Huge.cost (hu : Huge u) : Cost u 1 u := by
  simpa using cost_pow hu 1

theorem Limited.subpower (hx : Limited x) (hu : Huge u) : Subpower u x :=
  fun _ hq => (hx.lt (hu.rpow_rat (Rat.cast_pos.mp hq))).le

protected theorem Cost.one (hu : Huge u) : Cost u 0 1 :=
  Limited.one.subpower hu

protected theorem Cost.mul (hx : Cost u a x) (hy : Cost u b y) (hx' : 0 ≤ x) (hu : Huge u) :
    Cost u (a + b) (x * y) := by
  intro q hq
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr hq)
  have hs : b < ((q - r : ℚ) : ℝ) := by rw [Rat.cast_sub]; linarith
  calc x * y
    _ ≤ x * u ^ ((q - r : ℚ) : ★ ℝ) := mul_le_mul_of_nonneg_left (hy _ hs) hx'
    _ ≤ _ := by
      rw [Rat.cast_sub, rpow_sub hu.pos]
      rw [← mul_div_assoc, div_le_iff₀ (rpow_pos_of_pos hu.pos _), mul_comm x]
      exact mul_le_mul_of_nonneg_left (hx _ hr) (rpow_nonneg hu.nonneg _)

theorem Cost.mul' (hx : Cost u a x) (hy : Cost u b y) (hy' : 0 ≤ y) (hu : Huge u) :
    Cost u (a + b) (x * y) := by
  rw [mul_comm, add_comm]
  exact hy.mul hx hy' hu

protected theorem Cost.add (hx : Cost u a x) (hy : Cost u a y) (hu : Huge u) :
    Cost u a (x + y) := by
  have h2 : Cost u 0 2 := (Limited.ofNat 2).subpower hu
  rw [← zero_add a]
  refine (h2.mul (hx.max hy) (by norm_num) hu).of_le ?_
  rw [two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem Cost.add_max (hx : Cost u a x) (hy : Cost u b y) (hu : Huge u) :
    Cost u (max a b) (x + y) :=
  (hx.mono (le_max_left ..)).add (hy.mono (le_max_right ..)) hu

protected theorem Cost.sum {ι : Type*} {s : Finset ι} {f : ι → ★ ℝ}
    (h : ∀ i ∈ s, Cost u a (f i)) (hu : Huge u) : Cost u a (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Cost u a) (fun _ _ hx hy => hx.add hy hu) (.zero hu) h

protected theorem Cost.rpow (hx : Cost u a x) (hy : Limited y) (hx' : 0 ≤ x) (hy' : 0 ≤ y)
    (hu : Huge u) : Cost u (a * st y) (x ^ y) := by
  intro q hq
  obtain ⟨r,hr,hry⟩ := approx_mul hq
  refine (rpow_le_rpow hx' (hx _ hr) hy').trans ?_
  rw [← rpow_mul hu.nonneg]
  exact (((Limited.ratCast r).mul hy).cost_rpow hu) q
    (by rwa [(Limited.ratCast r).st_mul hy, st_ratCast])

protected theorem Cost.pow (hx : Cost u a x) (hx' : 0 ≤ x) (n : ℕ) (hu : Huge u) :
    Cost u (a * n) (x ^ n) := by
  simpa [rpow_natCast] using hx.rpow (Limited.natCast n) hx' (Nat.cast_nonneg _) hu

protected theorem Cost.sqrt (hx : Cost u a x) (hu : Huge u) : Cost u (a / 2) (sSqrt x) := by
  rcases le_total x 0 with h | h
  · rw [sqrt_eq_zero_of_nonpos h]; exact .zero hu
  have l : Limited (1 / 2) := limited_of_st_ne_zero (by simp [one_div])
  simpa [sqrt_eq_rpow, div_eq_mul_inv] using hx.rpow l h (by positivity) hu

protected theorem Cost.trans (hx : Cost v a x) (hv : Cost u b v) (ha : 0 ≤ a) (hv' : 0 ≤ v)
    (hu : Huge u) : Cost u (a * b) x := by
  intro q hq
  obtain ⟨r,hr,hrb⟩ := approx_mul hq
  have hr' := (Rat.cast_pos (K := ★ ℝ)).mpr (Rat.cast_pos.mp (ha.trans_lt hr))
  exact (hx _ hr).trans (hv.rpow (Limited.ratCast r) hv' hr'.le hu q
    (by rwa [st_ratCast, mul_comm]))

theorem Cost.tiny (hx : Cost u a x) (ha : a < 0) (hx' : 0 ≤ x) (hu : Huge u) : Tiny x := by
  obtain ⟨q, hq, hq0⟩ := exists_rat_btwn ha
  have h := (hu.rpow_rat (neg_pos.mpr (show q < 0 by exact_mod_cast hq0))).inv
  rw [Rat.cast_neg, rpow_neg hu.nonneg, inv_inv] at h
  exact h.of_le hx' (hx _ hq)

theorem Cost.poly (hx : Cost u a x) : Poly u x := by
  obtain ⟨n, hn⟩ := exists_nat_gt a
  exact ⟨n, by simpa [rpow_natCast] using hx n (by simpa)⟩

theorem cost_rpow_iff (hu : Huge u) (hx : Limited x) :
    Cost u a (u ^ x) ↔ st x ≤ a := by
  refine ⟨fun h => le_of_not_gt ?_, (hx.cost_rpow hu).mono⟩
  exact fun ha => (h.lt_rpow hu hx ha).false

theorem cost_exp_iff (hu : Huge u) (hx : Limited (x / sLog u)) :
    Cost u a (sExp x) ↔ st (x / sLog u) ≤ a := by
  rw [← cost_rpow_iff hu hx, rpow_def_of_pos hu.pos, mul_div_cancel₀ _ hu.log.ne_zero]

theorem cost_iff_log (hu : Huge u) (hx : 0 < x) (hl : Limited (sLog x / sLog u)) :
    Cost u a x ↔ st (sLog x / sLog u) ≤ a := by
  rw [← cost_exp_iff hu hl, exp_log hx]

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
