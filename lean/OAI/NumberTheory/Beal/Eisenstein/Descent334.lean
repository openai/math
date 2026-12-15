/-
Compare Mathlib.Data.Nat.Prime.Int.
The proofs that 2 and 3 are prime also occur in this module.

Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module

public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

/-!
# An elementary descent for the (3,3,4) case

The trick (for `3 ∣ z` in `x^3+y^3=z^4`) is to descend on primitive pairs `X,Y`
whose sum is a square and product has shape `±4^k * 243 * b^8`.

* Orient so `3 ∤ X`. Then `X = 4^j * a^8`, sign fixed by squares mod 3.
* Looking mod 32 forces the sum odd and `8 ∤ X`. Hence `j ≤ 1`.
* Factor `-Y` as `(r+w)(r-w)` where `r^2 = X` and `w^2 = X+Y`.
  Divide both factors by 2 if both even.
  This produces a new primitive pair with square sum and **strictly**
  smaller absolute product of the same shape.
-/

namespace OAI.NumberTheory.Beal.Eisenstein.Descent334

private theorem two : Prime (2:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_two
private theorem three : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three

variable {x y c : ℤ}

private theorem cop_other {p : ℤ} (hp : Prime p) (hc : IsCoprime x y)
    (hn : ¬IsCoprime p x) : IsCoprime p y := by
  rw [hp.coprime_iff_not_dvd, not_not] at hn
  exact hc.of_isCoprime_of_dvd_left hn

private def Shape (c x : ℤ) : Prop :=
  ∃ k : ℕ, ∃ t : ℤ, Associated x (4^k * (c * t^8))

private theorem Shape.dvd (h : Shape c x) : c ∣ x := by
  obtain ⟨_,_,h⟩ := h
  exact h.dvd_iff_dvd_right.mpr (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

private theorem Shape.neg (h : Shape c x) : Shape c (-x) := by
  obtain ⟨k,t,h⟩ := h
  exact ⟨k,t,(Int.associated_iff_natAbs.mpr (Int.natAbs_neg _)).trans h⟩

private theorem Shape.divFour (h : Shape 243 (4*x)) : Shape 243 x := by
  obtain ⟨_|k,t,h⟩ := h
  · rw [pow_zero, one_mul] at h
    have hd : (2:ℤ) ∣ 243 * t^8 := h.dvd_iff_dvd_right.mp (by omega)
    obtain ⟨b,rfl⟩ := two.dvd_of_dvd_pow ((two.dvd_or_dvd hd).resolve_left (by decide))
    rw [show 243 * (2*b)^8 = 4*(4^3 * (243*b^8)) by ring] at h
    exact ⟨3,b,h.of_mul_left (Associated.refl _) (by decide)⟩
  · rw [pow_succ', mul_assoc] at h
    exact ⟨k,t,h.of_mul_left (Associated.refl _) (by decide)⟩

private theorem Shape.mul_const (h : Shape 1 y) : Shape c (c*y) := by
  obtain ⟨k,t,h⟩ := h
  refine ⟨k,t,?_⟩
  rw [mul_left_comm]
  rw [one_mul] at h
  exact h.mul_left _

private theorem Shape.splitRight (hc : IsCoprime x y) (ho : IsCoprime 2 x)
    {k : ℕ} {t : ℤ} (h : Associated (x*y) (4^k * t^8)) :
    Shape 1 x ∧ Shape 1 y := by
  have hc' : IsCoprime (4^k) x := by
    rw [show (4:ℤ) = 2^2 by decide]
    exact ho.pow_left.pow_left
  obtain ⟨b,rfl⟩ := hc'.dvd_of_dvd_mul_left (h.dvd_iff_dvd_right.mpr (dvd_mul_right ..))
  rw [mul_left_comm] at h
  have hs := (h.of_mul_left (Associated.refl _) (pow_ne_zero _ (by decide))).symm
  have hc'' := hc.of_mul_right_right
  obtain ⟨s,hsx⟩ := exists_associated_pow_of_associated_pow_mul hc'' hs
  rw [mul_comm x] at hs
  obtain ⟨v,hvb⟩ := exists_associated_pow_of_associated_pow_mul hc''.symm hs
  exact ⟨⟨0,s,by simpa using hsx.symm⟩, ⟨k,v,by rw [one_mul]; exact hvb.symm.mul_left _⟩⟩

private theorem Shape.split (hc : IsCoprime x y) (hx : IsCoprime 3 x)
    (h : Shape 243 (x*y)) : Shape 1 x ∧ Shape 243 y := by
  have hx' : IsCoprime 243 x := by
    rw [show (243:ℤ) = 3^5 by decide]
    exact hx.pow_left
  obtain ⟨b,rfl⟩ := hx'.dvd_of_dvd_mul_left h.dvd
  obtain ⟨k,t,h⟩ := h
  rw [mul_left_comm, mul_left_comm (4^k)] at h
  have h' := h.of_mul_left (Associated.refl _) (by decide)
  have hc' := hc.of_mul_right_right
  obtain ⟨h1,h2⟩ : Shape 1 x ∧ Shape 1 b := by
    by_cases ho : IsCoprime 2 x
    · exact Shape.splitRight hc' ho h'
    rw [mul_comm x] at h'
    exact (Shape.splitRight hc'.symm (cop_other two hc' ho) h').symm
  exact ⟨h1,h2.mul_const⟩

private theorem Shape.small (h : Shape c x) (h8 : ¬8 ∣ x) :
    ∃ d t : ℤ, t%2 = 1 ∧ (d=1 ∨ d=4) ∧ Associated x (d * (c * t^8)) := by
  obtain ⟨k,t,h⟩ := h
  rw [h.dvd_iff_dvd_right] at h8
  refine ⟨_,t,?_,?_,h⟩
  · by_contra hn
    obtain ⟨u,rfl⟩ : 2 ∣ t := by omega
    exact h8 ⟨4^k*(c*(32*u^8)), by ring⟩
  · match k with
    | 0 | 1 => decide
    | k+2 => exact (h8 ⟨2*4^k*(c*t^8), by ring⟩).elim

private theorem powMod (x m : ℤ) (n : ℕ) : x^n % m = (x%m)^n % m :=
  Int.ModEq.pow n (Int.emod_emod x m).symm

private theorem odd_eighth (ho : x%2 = 1) : x^8%32 = 1 := by
  rw [powMod]
  have h0 := Int.emod_nonneg x (by decide : (32:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 32)
  have hh : x%32%2 = 1 := by omega
  generalize x%32 = r at h0 h1 hh ⊢
  interval_cases r <;> revert hh <;> decide

private theorem Shape.mod32 (h : Shape c x) (ho : x%2 = 1) :
    x%32 = c%32 ∨ x%32 = (-c)%32 := by
  obtain ⟨_,t,ht,rfl|rfl,h⟩ := h.small (by omega)
  · rw [one_mul, Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at h
    rcases h with rfl|rfl
    · left; rw [Int.mul_emod,odd_eighth ht,mul_one,Int.emod_emod]
    · right; rw [← neg_mul,Int.mul_emod,odd_eighth ht,mul_one,Int.emod_emod]
  · have : 4 ∣ x := h.dvd_iff_dvd_right.mpr (dvd_mul_right ..)
    omega

variable {w : ℤ}

private theorem not_both_odd (hx : Shape 1 x) (hy : Shape 243 y) (hs : x+y = w^2)
    (hxo : x%2 = 1) (hyo : y%2 = 1) : False := by
  have h := congrArg (·%32) hs
  rw [Int.add_emod, powMod] at h
  have check : ∀ r : Fin 32,
      let s := (r.val : ℤ)^2%32
      20 ≠ s ∧ 14 ≠ s ∧ 18 ≠ s ∧ 12 ≠ s := by decide
  let r : Fin 32 := ⟨(w%32).toNat, by omega⟩
  specialize check r
  have hr : (r.val : ℤ) = w%32 := Int.toNat_of_nonneg (by omega)
  rw [hr] at check
  rcases hx.mod32 hxo with h1 | h1 <;> rcases hy.mod32 hyo with h2|h2 <;>
    rw [h1,h2] at h
  · exact check.1 h
  · exact check.2.1 h
  · exact check.2.2.1 h
  · exact check.2.2.2 h

private theorem odd_or (hc : IsCoprime x y) : x%2 = 1 ∨ y%2 = 1 := by
  by_cases hd : IsCoprime 2 x
  · rw [two.coprime_iff_not_dvd] at hd; omega
  · have hd' := cop_other two hc hd
    rw [two.coprime_iff_not_dvd] at hd'; omega

public theorem sq_three (w : ℤ) : w^2%3 = 0 ∨ w^2%3 = 1 := by
  rw [powMod]
  have h0 := Int.emod_nonneg w (by decide : (3:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 3)
  generalize w%3 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem sq_eight (w : ℤ) : w^2%8 = 0 ∨ w^2%8 = 1 ∨ w^2%8 = 4 := by
  rw [powMod]
  have h0 := Int.emod_nonneg w (by decide : (8:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 8)
  generalize w%8 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem classify (hc : IsCoprime x y) (hs : x+y = w^2)
    (hx3 : IsCoprime 3 x) (hx : Shape 1 x) (hy : Shape 243 y) :
    w%2 = 1 ∧ ∃ t : ℤ, t%2 = 1 ∧ (x = t^8 ∨ x = 4 * t^8) := by
  have ho := odd_or hc
  constructor
  · have hn := not_both_odd hx hy hs
    have hw : ¬ 2 ∣ w^2 := by
      intro hd
      exact hn (by omega) (by omega)
    rw [two.dvd_pow_iff_dvd (by decide)] at hw
    omega
  have h8 : ¬8 ∣ x := by
    intro hd
    have hy' := hy.mod32 (by omega)
    have hw := sq_eight w
    omega
  obtain ⟨d,t,ht,hd,ha⟩ := hx.small h8
  rw [one_mul, Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at ha
  refine ⟨t,ht,?_⟩
  have hx' : x%3 = 1 := by
    rw [three.coprime_iff_not_dvd] at hx3
    have hd' : 3 ∣ y := dvd_trans (by decide) hy.dvd
    have hw := sq_three w
    omega
  have h4 := sq_three (t^4)
  rw [← pow_mul] at h4
  change t^8%3 = 0 ∨ t^8%3 = 1 at h4
  rcases hd with rfl|rfl <;> omega

private structure Pair (x y : ℤ) : Prop where
  ne : x*y ≠ 0
  cop : IsCoprime (x+y) (x*y)
  shape : Shape 243 (x*y)
  sum_sq : ∃ w : ℤ, x+y = w^2

private theorem Pair.swap (h : Pair x y) : Pair y x := by
  constructor
  · rw [mul_comm]; exact h.ne
  · rw [add_comm,mul_comm]; exact h.cop
  · rw [mul_comm]; exact h.shape
  · simpa [add_comm] using h.sum_sq

private theorem Pair.coprime (h : Pair x y) : IsCoprime x y := by
  have h' : IsCoprime x (y+x*1) := by simpa [add_comm] using h.cop.of_mul_right_left.symm
  exact h'.of_add_mul_left_right

private theorem smaller_oriented (h : Pair x y) (h3 : IsCoprime 3 x) :
    ∃ a b : ℤ, (a*b).natAbs < (x*y).natAbs ∧ Pair a b := by
  obtain ⟨w,hs⟩ := h.sum_sq
  have hc := h.coprime
  have hx0 := left_ne_zero_of_mul h.ne
  have hy0 := right_ne_zero_of_mul h.ne
  obtain ⟨hx,hy⟩ := Shape.split hc h3 h.shape
  obtain ⟨hw,t,ht,hx'|hx'⟩ := classify hc hs h3 hx hy
  · have ho : t^4%2 = 1 := by rw [powMod,ht]; decide
    obtain ⟨a,ha⟩ : 2 ∣ t^4 + w := by omega
    obtain ⟨b,hb⟩ : 2 ∣ t^4 - w := by omega
    have hab : -y = 4*(a*b) := by
      calc
        _ = (t^4+w)*(t^4-w) := by rw [hx'] at hs; linear_combination -hs
        _ = _ := by rw [ha,hb]; ring
    have hs' : a+b = t^4 := by omega
    have hyabs : y.natAbs = 4*(a*b).natAbs := by rw [← Int.natAbs_neg y,hab,Int.natAbs_mul]; rfl
    refine ⟨a,b,lt_of_lt_of_le (b := y.natAbs) (by omega) ?_, ⟨by omega, ?_, ?_, ?_⟩⟩
    · rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · have hd : a+b ∣ x := ⟨t^4, by rw [hs',hx']; ring⟩
      have hcp := (hc.of_isCoprime_of_dvd_left hd).neg_right
      rw [hab] at hcp
      exact hcp.of_mul_right_right
    · exact Shape.divFour (hab ▸ hy.neg)
    · exact ⟨t^2, by rw [hs']; ring⟩
  · let a := 2*t^4 + w
    let b := 2*t^4 - w
    have hab : a*b = -y := by
      dsimp [a,b]
      rw [hx'] at hs
      linear_combination hs
    have hd : a+b ∣ x := ⟨t^4, by rw [hx']; dsimp [a,b]; ring⟩
    refine ⟨a,b,?_,⟨?_, ?_, ?_, 2*t^2, by dsimp [a,b]; ring⟩⟩
    · rw [hab, Int.natAbs_neg, Int.natAbs_mul, lt_mul_iff_one_lt_left (by omega)]
      omega
    · rwa [hab, neg_ne_zero]
    · rw [hab]; exact (hc.of_isCoprime_of_dvd_left hd).neg_right
    · rw [hab]; exact hy.neg

private theorem impossible (h : Pair x y) : False := by
  induction hm : (x*y).natAbs using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨a,b,lt,hab⟩ : ∃ a b : ℤ, (a*b).natAbs < (x*y).natAbs ∧ Pair a b := by
      by_cases h3 : IsCoprime 3 x
      · exact smaller_oriented h h3
      rw [mul_comm x]
      exact smaller_oriented h.swap (cop_other three h.coprime h3)
    rw [hm] at lt
    exact ih _ lt hab rfl

private theorem two_mod_four {d : ℤ} (h : d^2%8 = 4) : d%4 = 2 := by
  rw [powMod] at h
  rw [show d%4 = d%8%4 by omega]
  have h0 := Int.emod_nonneg d (by decide : (8:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos d (by decide : (0:ℤ) < 8)
  generalize d%8 = r at h0 h1 h ⊢
  interval_cases r <;> revert h <;> decide

/-- An impossibility used for the second case of `x^3+y^3=z^4`. -/
public theorem no_second {t s d : ℤ} (hs : s ≠ 0)
    (hc : IsCoprime t (243*s^8)) (he : d^2 + 243*s^8 = 4*t^4) :
    False := by
  have hp : Shape 243 (243*s^8) := ⟨0,s,by rw [pow_zero,one_mul]⟩
  have hn : 243*s^8 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hs)
  have hf : (2*t^2+d)*(2*t^2-d) = 243*s^8 := by linear_combination -he
  by_cases ho : IsCoprime 2 (243*s^8)
  · apply impossible (x := 2*t^2+d) (y := 2*t^2-d)
    have ha : 2*t^2+d + (2*t^2-d) = (2*t)^2 := by ring
    exact ⟨hf.symm ▸ hn, by rw [ha,hf]; exact (ho.mul_left hc).pow_left,
      hf.symm ▸ hp, _, ha⟩
  have ht : t%2 = 1 := by
    have ht' := two.coprime_iff_not_dvd.mp (cop_other two hc.symm ho)
    omega
  have h2 : t^2%2 = 1 := by rw [powMod,ht]; decide
  have hd : d%4 = 2 := by
    rw [two.coprime_iff_not_dvd, not_not] at ho
    have h4 : t^4%2 = 1 := by rw [powMod,ht]; decide
    obtain ⟨s',hs'⟩ := two.dvd_of_dvd_pow ((two.dvd_or_dvd ho).resolve_left (by decide))
    have h8 : 8 ∣ s^8 := ⟨32*s'^8, by rw [hs']; ring⟩
    exact two_mod_four (by omega)
  obtain ⟨x,hx⟩ : 4 ∣ 2*t^2+d := by omega
  obtain ⟨y,hy⟩ : 4 ∣ 2*t^2-d := by omega
  have ha : x+y = t^2 := by omega
  rw [hx,hy] at hf
  have hm : 243*s^8 = 4*(4*(x*y)) := by rw [← hf]; ring
  rw [hm] at hp hn hc
  exact impossible (x := x) (y := y)
    ⟨by omega, by rw [ha]; exact hc.of_mul_right_right.of_mul_right_right.pow_left,
      hp.divFour.divFour, t, ha⟩

end OAI.NumberTheory.Beal.Eisenstein.Descent334
