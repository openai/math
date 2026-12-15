module

public import OAI.NumberTheory.Beal.Eisenstein.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace OAI.NumberTheory.Beal.Eisenstein
open QuadraticAlgebra

public theorem coprime_coord {α : Eisenstein} (h : IsCoprime α (star α)) :
    IsCoprime α.re α.im := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a.re + b.re, -a.im - b.re + b.im, ?_⟩
  have h' := congrArg re h
  simp only [re_add, re_mul, re_star, im_star, re_one] at h'
  linear_combination h'

variable {x y z : ℤ} {n : ℕ}

private theorem p3 : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three

/-- The cube pair gives an Eisenstein integer α, after removing possible
common factor `sqrtm3`. We place ω on both sides of the pair to simplify trace. -/
public theorem pair (hc : IsCoprime x y) :
    ∃ e : ℕ, ∃ α : Eisenstein, e ≤ 1 ∧ (e = 1 ↔ 3 ∣ x+y) ∧
      ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * α ∧
      IsCoprime α.norm (x+y) ∧ IsCoprime α.norm 3 := by
  have hx : IsCoprime x (x+y) := by simpa [add_comm] using hc.add_mul_left_right 1
  have hy : IsCoprime y (x+y) := by simpa using hc.symm.add_mul_left_right 1
  by_cases hd : 3 ∣ x+y
  · obtain ⟨k,hk⟩ := hd
    obtain rfl : x = 3*k-y := by omega
    let α : Eisenstein := ⟨2*k-y,k⟩
    have hα : IsCoprime α.norm (3*k-y+y) := by
      rw [show α.norm = -((3*k-y)*y) + (3*k-y+y)*k by simp only [α,norm_def]; ring]
      exact (hx.mul_left hy).neg_left.add_mul_left_left k
    refine ⟨1,α,le_rfl,by simp [hk], ?_, hα, hα.of_isCoprime_of_dvd_right ⟨k,hk⟩⟩
    ext <;> simp [sqrtm3, sq, α] <;> ring
  refine ⟨0,ω * (x : Eisenstein) + ω^2 * (y : Eisenstein),by decide, by simp [hd], by simp, ?_⟩
  have hc3 := p3.coprime_iff_not_dvd.mpr hd
  have he : (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm =
      -(3*(x*y)) + (x+y)*(x+y) := by simp [norm_def,sq]; ring
  rw [he]
  refine ⟨(hc3.mul_left (hx.mul_left hy)).neg_left.add_mul_left_left _, ?_⟩
  rw [add_comm, ← mul_neg]
  exact (hc3.symm.mul_left hc3.symm).add_mul_left_left _

private theorem unit_absorb (hn : ¬3 ∣ n) {u : Eisenstein} (hu : IsUnit u) :
    ∃ v : Eisenstein, u = v ^ n ∨ u = -(v ^ n) := by
  have hsq : (n*n)%3 = 1 := by
    rw [Nat.mul_mod]
    rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with h|h <;> rw [h]
  refine ⟨u^n, ?_⟩
  obtain ⟨k,hk⟩ : ∃ k, n*n = 1 + 3*k := ⟨n*n/3, by omega⟩
  rw [← pow_mul, hk, pow_add, pow_one, pow_mul]
  rcases unit_cube hu with h|h
  · simp [h]
  rcases Nat.even_or_odd k with he|ho
  · simp [h, he.neg_one_pow]
  · simp [h, ho.neg_one_pow]

public theorem absorb (hn : ¬3 ∣ n) {u α : Eisenstein}
    (h : Associated (u ^ n) α) :
    ∃ β : Eisenstein, α = β ^ n ∨ (¬Odd n ∧ α = -(β ^ n)) := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨v,hv|hv⟩ := unit_absorb hn w.isUnit
  · exact ⟨u*v, Or.inl (by rw [mul_pow,hv])⟩
  rw [hv, mul_neg, ← mul_pow]
  by_cases ho : Odd n
  · exact ⟨-(u*v), Or.inl (by rw [ho.neg_pow])⟩
  · exact ⟨u*v, Or.inr ⟨ho,rfl⟩⟩

/-- Coprimality against the conjugate follows by testing the trace. -/
public theorem pair_coprime {d α : Eisenstein}
    (he : ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = d * α)
    (hc : IsCoprime α.norm (x+y)) : IsCoprime α (star α) := by
  have hc' : IsCoprime (α.norm : Eisenstein) ((x+y : ℤ) : Eisenstein) :=
    hc.map (Int.castRingHom Eisenstein)
  have ht : star d * star α + d * α = -((x+y : ℤ) : Eisenstein) := by
    rw [← star_mul', ← he]
    ext <;> simp [sq] <;> ring
  rw [cast_norm] at hc'
  have hn := hc'.of_mul_left_left.neg_right
  rw [← ht] at hn
  exact hn.of_add_mul_right_right.of_mul_right_right

private theorem splitElem {α : Eisenstein} {t : ℤ}
    (hc : IsCoprime α (star α)) (ht : IsCoprime α.norm t)
    (hn : ¬3 ∣ n) (he : α.norm * t = z ^ n) :
    ∃ β : Eisenstein,
      (α = β^n ∨ (¬Odd n ∧ α = -(β^n))) ∧
      IsCoprime β (star β) := by
  have he' := congrArg (Int.cast (R := Eisenstein)) he
  rw [Int.cast_mul, Int.cast_pow, cast_norm, mul_assoc] at he'
  have ht' : IsCoprime (α.norm : Eisenstein) (t : Eisenstein) :=
    ht.map (Int.castRingHom Eisenstein)
  rw [cast_norm] at ht'
  obtain ⟨u,hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (hc.mul_right ht'.of_mul_left_left) he'
  obtain ⟨β,hβ⟩ := absorb hn hu
  obtain ⟨k,rfl⟩ : β ∣ α := by
    have hd : β ∣ β^n := dvd_pow_self _ (by omega)
    rcases hβ with rfl | ⟨_,rfl⟩
    · exact hd
    · exact dvd_neg.mpr hd
  rw [star_mul'] at hc
  exact ⟨β,hβ,hc.of_mul_left_left.of_mul_right_left⟩

public structure SplitData (x y z : ℤ) (n e : ℕ)
    (s : ℤ) (β : Eisenstein) : Prop where
  e_le : e ≤ 1
  e_sum : e = 1 ↔ 3 ∣ x+y
  e_z : e = 1 ↔ 3 ∣ z
  sum_eq : x+y = 3^(e*(n-1))*s^n
  norm_eq : x^2 - x*y + y^2 = 3^e * β.norm^n
  z_eq : z = 3^e * s * β.norm
  s_pos : 0 < s
  norm_pos : 0 < β.norm
  coprime : IsCoprime β (star β)
  coprime_three : IsCoprime β.norm 3
  coprime_sum : IsCoprime β.norm (x+y)

private theorem splitRest {w : ℤ} {e : ℕ}
    (hn : n ≠ 0) (hz : 0 < z) (hw : 0 ≤ w)
    (he : e ≤ 1) (h : w ^ n * (3^e * (x+y)) = z ^ n) :
    0 < w ∧ ∃ s : ℤ, 0 < s ∧ z = 3^e * s * w ∧
      x+y = 3^(e*(n-1))*s^n := by
  obtain ⟨k,rfl⟩ : w ∣ z := (Int.pow_dvd_pow_iff hn).mp ⟨_,h.symm⟩
  have hk : 0 < k := pos_of_mul_pos_right hz hw
  have hw' : 0 < w := pos_of_mul_pos_left hz hk.le
  rw [mul_pow] at h
  have h' := mul_left_cancel₀ (pow_ne_zero n hw'.ne') h
  obtain ⟨s,rfl⟩ : (3:ℤ)^e ∣ k := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · simp
    · rw [pow_one] at h' ⊢
      exact p3.dvd_of_dvd_pow ⟨_, h'.symm⟩
  have hp : 0 < (3:ℤ)^e := pow_pos (by decide) _
  refine ⟨hw',s,pos_of_mul_pos_right hk hp.le, mul_comm .., ?_⟩
  apply mul_left_cancel₀ hp.ne'
  rw [h',mul_pow,pow_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]

private theorem three_z (hn : n ≠ 0) (he : x^3+y^3 = z^n) :
    3 ∣ x+y ↔ 3 ∣ z := by
  have h : (x+y)^3 = z^n + 3*(x*y*(x+y)) := by rw [← he]; ring
  rw [← p3.dvd_pow_iff_dvd hn (a := z),
    ← p3.dvd_pow_iff_dvd (by decide : 3 ≠ 0), h, dvd_add_left (dvd_mul_right ..)]

/-- Eisenstein power factorization for a primitive two-cube solution, up to sign. -/
public theorem split_pm (hn : ¬3 ∣ n) (hc : IsCoprime x y) (hz : 0 < z)
    (he : x^3+y^3 = z^n) :
    ∃ e s β, SplitData x y z n e s β ∧
      (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * β^n ∨
        (¬Odd n ∧ ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = -(sqrtm3^e * β^n))) := by
  obtain ⟨e,α,he1,hes,hα,hs,h3⟩ := pair hc
  have hq : x^2 - x*y + y^2 = 3^e * α.norm := by
    calc
      _ = (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm := by
        simp [norm_def,sq]; ring
      _ = _ := by rw [hα,map_mul,map_pow,sqrtm3_norm]
  have hp : α.norm * (3^e * (x+y)) = z^n := by
    rw [← he, ← mul_assoc, mul_comm α.norm, ← hq]; ring
  obtain ⟨β,hβ,hcβ⟩ :=
    splitElem (pair_coprime hα hs) (h3.pow_right.mul_right hs) hn hp
  have hn0 : n ≠ 0 := by omega
  have ht : α.norm = β.norm ^ n := by
    rcases hβ with rfl | ⟨_,rfl⟩ <;> simp
  rw [ht] at hq hp hs h3
  obtain ⟨hw,s,hsp,hze,hse⟩ := splitRest hn0 hz (norm_nonneg _) he1 hp
  refine ⟨e,s,β,⟨he1,hes,hes.trans (three_z hn0 he),hse,hq,hze,hsp,hw,hcβ,
    h3.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0),
    hs.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0)⟩, ?_⟩
  rcases hβ with rfl | ⟨hno,rfl⟩
  · exact Or.inl hα
  · exact Or.inr ⟨hno, hα.trans (mul_neg ..)⟩

/-- Eisenstein power factorization for a primitive two-cube solution,
for odd exponent coprime to 3. -/
public theorem split (hn : ¬3 ∣ n) (ho : Odd n) (hc : IsCoprime x y)
    (hz : 0 < z) (he : x^3+y^3 = z^n) :
    ∃ e s β, SplitData x y z n e s β ∧
      ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * β^n := by
  obtain ⟨e,s,β,hd,h|⟨hno,_⟩⟩ := split_pm hn hc hz he
  · exact ⟨e,s,β,hd,h⟩
  · exact (hno ho).elim

end OAI.NumberTheory.Beal.Eisenstein
