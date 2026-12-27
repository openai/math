module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Symbol
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Audit

namespace Symbol
variable {M : ℚ → ℝ} (hM : Symbol M)


private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 137) := ⟨by decide⟩

private lemma decode (p : ℕ) [Fact p.Prime] (hp : 2 < p) (x : ℕ) :
    jacobiSym x p = if digit p x = 0 then 0 else if digit p x = 1 then 1 else -1 := by
  have d : digit p x = (jacobiSym x p : ZMod p).val := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_pow, Int.cast_natCast, ← Nat.cast_pow,ZMod.val_natCast]
    rfl
  have m : (-1 : ZMod p).val = p-1 := by
    cases p
    · omega
    · exact ZMod.val_neg_one _
  rw [d]
  rcases jacobiSym.trichotomy x p with e|e|e <;> rw [e]
  · simp
  · rw [Int.cast_one,ZMod.val_one]; simp
  · rw [Int.cast_neg,Int.cast_one,m,_root_.ite_eq_right (by omega),_root_.ite_eq_right (by omega)]

private lemma chi (x : ℕ) :
    jacobiSym x 2329 =
      if digit 17 x = 0 ∨ digit 137 x = 0 then 0
      else if digit 17 x = 1 ↔ digit 137 x = 1 then 1 else -1 := by
  rw [show 2329 = 17 * 137 by decide,jacobiSym.mul_right,
      decode _ (by decide), decode _ (by decide)]
  by_cases h : digit 17 x = 0
  · simp [h]
  by_cases h' : digit 137 x = 0
  · simp [h']
  simp only [h,h',_root_.ite_false,or_self]
  by_cases g : digit 17 x = 1 <;> by_cases g' : digit 137 x = 1 <;> simp [g,g']

private lemma local_inv (p : ℕ) [Fact p.Prime]
    (h : (2329 : ZMod p) = 0) (h' : (8 : ZMod p) ≠ 0) (e : p-1 ∣ 272)
    (x : ℕ) (hx : digit p x ≠ 0) : (2329+8*x)^272 ≡ 1 [MOD p] := by
  have v : (x : ZMod p) ≠ 0 := by
    intro g
    apply hx
    rw [digit, ← ZMod.val_natCast, Nat.cast_pow, g, zero_pow
      (by have := (Fact.out : p.Prime).two_le; omega),ZMod.val_zero]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  obtain ⟨k,hk⟩ := e
  rw [h,zero_add,hk,pow_mul,ZMod.pow_card_sub_one_eq_one (mul_ne_zero h' v),one_pow]

set_option exponentiation.threshold 300 in
private lemma inv (x : ℕ) (p : digit 17 x ≠ 0) (q : digit 137 x ≠ 0) :
    ∃ b : ℤ, ((2329+8*x : ℕ) : ℤ) * (((2329+8*x)^271 % 18632:ℕ) : ℤ)
      - b * ((18632:ℕ) : ℤ) = 1 := by
  have a : (2329+8*x)^272 ≡ 1 [MOD 18632] := by
    rw [show 18632 = 8 * (17*137) by decide,
        ← Nat.modEq_and_modEq_iff_modEq_mul (by decide), ← Nat.modEq_and_modEq_iff_modEq_mul (by decide)]
    refine ⟨?_, local_inv _ (by decide) (by decide) (by decide) x p,
      local_inv _ (by decide) (by decide) (by decide) x q⟩
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast
    rw [show (8:ZMod 8) = 0 by decide, zero_mul,add_zero, show (2329 : ZMod 8) = 1 by decide, one_pow]
  let u := 2329+8*x
  let d := u^271 % 18632
  have e : ((18632:ℕ):ℤ) ∣ (u : ℤ)*d - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    change ((↑((u : ℤ)*(u^271 % 18632:ℕ) - 1)) : ZMod 18632) = 0
    rw [Int.cast_sub,Int.cast_one,Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod,
      ← Nat.cast_mul, ← pow_succ',sub_eq_zero]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr a |>.trans (Nat.cast_one)
  obtain ⟨b,hb⟩ := e
  exact ⟨b, by rw [mul_comm b,←hb]; exact sub_sub_self _ _⟩

include hM in
private lemma addend (x : ℕ) :
    (jacobiSym x 2329 : ℝ) * M (1/8+x/2329) = (term x - 61 : ℝ) * M 0 := by
  rw [chi,term]
  split
  · norm_num
  next g =>
    dsimp only
    let d := (2329+8*x)^271 % 18632
    obtain ⟨b,eq⟩ := inv x (not_or.mp g).1 (not_or.mp g).2
    have lt : d < 18632 := Nat.mod_lt _ (by decide)
    have time : 18632 * (18632+d) ≤ 2^30 := by omega
    have f := hM.route_formula lt time eq
    have e : ((((2329+8*x:ℕ):ℤ):ℚ) / (18632:ℕ)) = 1/8+x/2329 := by push_cast; ring
    rw [←e,f]
    split
    · push_cast
      ring
    · rw [Nat.cast_sub (route_le 30 18632 d)]
      push_cast
      ring

private lemma sum_total (k n : ℕ) :
    total k n = ∑ i ∈ Finset.range (2^k), if n+i < 2329 then term (n+i) else 0 := by
  induction k generalizing n with
  | zero =>
    change (if n < 2329 then term n else 0) = _
    simp
  | succ k ih =>
    change total k n + total k (n+2^k) = _
    rw [ih,ih,pow_succ,mul_two,Finset.sum_range_add]
    simp only [Nat.add_assoc]

private lemma sum_term :
    ∑ x ∈ Finset.range 2329, term x = 142325 := by
  have : {i ∈ Finset.range (2^12) | i < 2329} = Finset.range 2329 := by
    ext; simp; omega
  simpa only [sum_total,Nat.zero_add, ← Finset.sum_filter,this] using value

include hM in
theorem sum :
    ∑ x ∈ Finset.range 2329, (jacobiSym x 2329 : ℝ) * M (1/8+x/2329) = 256 * M 0 := by
  simp_rw [hM.addend]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_term,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  norm_num

end Symbol

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
