module

public import OAI.NumberTheory.Beal.TwoCubes.Data
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

namespace Solution

/-- Factor a power difference. The two factors generate an ideal containing n. -/
private lemma factor {R : Type*} [CommRing R] {x y : R} (c : IsCoprime x y) (n : ℕ) :
    ∃ g a b : R, (x - y) * g = x^n - y^n ∧ a * (x - y) + b * g = n := by
  let g := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have z : (n : R) ∈ Ideal.span {x-y, g} := by
    let f := Ideal.Quotient.mk (Ideal.span {x-y, g})
    have e : f x = f y := Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
    have u := (c.map f).symm.isUnit_of_dvd (dvd_of_eq e.symm)
    have z : f g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    unfold g at z
    rw [RingHom.map_geom_sum₂, e, geom_sum₂_self, (u.pow _).mul_left_eq_zero] at z
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_natCast])
  obtain ⟨a,b,z⟩ := Ideal.mem_span_pair.mp z
  exact ⟨g,a,b,(Commute.all x y).mul_geom_sum₂ n,z⟩

private lemma shift {x f g a b n : ℤ} (c : IsCoprime x n)
    (id : a*f + b*g = n) (dvd : x ∣ f) : IsCoprime x g := by
  obtain ⟨r,h⟩ := dvd_mul_of_dvd_right dvd a
  rw [← id, h, add_comm] at c
  exact c.of_add_mul_left_right.of_mul_right_right

private lemma extract {D f g s a b : ℤ} {n : ℕ} (pn : Prime (n:ℤ)) (odd : Odd n)
    (dn : D ≠ 0) (c : IsCoprime D n) (ne : s ≠ 0) (dvd : D ∣ f)
    (eq : f*g = D^(n-1) * s^n) (id : a*f + b*g = n) :
    ∃ i : ℕ, ∃ d : ℤ, d ≠ 0 ∧ f = D^(n-1) * ((n:ℤ)^i * d^n) := by
  obtain ⟨k,rfl⟩ : D^(n-1) ∣ f :=
    (shift c id dvd).pow_left.dvd_of_dvd_mul_right ⟨_,eq⟩
  rw [mul_assoc] at eq
  have prod := mul_left_cancel₀ (pow_ne_zero _ dn) eq
  have nk : k ≠ 0 := left_ne_zero_of_mul (prod.symm ▸ pow_ne_zero _ ne)
  obtain ⟨i,l,nd,rfl⟩ := WfDvdMonoid.max_power_factor nk pn.irreducible
  have cp := (pn.coprime_iff_not_dvd.mpr nd).symm
  rw [mul_comm _ l, mul_assoc] at prod
  obtain ⟨d,rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
    (cp.pow_right.mul_right (shift cp id (dvd_mul_of_dvd_right (dvd_mul_left ..) _))) odd prod
  refine ⟨i,d,?_,rfl⟩
  rintro rfl
  exact nk (by rw [zero_pow odd.pos.ne', mul_zero])

/-- Project the factorization and ideal identity to integers. -/
private lemma project {r x y : Eisenstein} (c : IsCoprime x y) {n : ℕ}
    (hr : r.re = 1) {f z : ℤ} (ne : z ≠ 0)
    (hf : r * (x-y) = -(f : Eisenstein))
    (eq : r * (x^n - y^n) = -(z : Eisenstein)) :
    ∃ g a b : ℤ, f*g = z ∧ a*f + b*g = n := by
  obtain ⟨g,a,b,fact,id⟩ := factor c n
  rw [← fact, ← mul_assoc, hf, neg_mul, neg_inj] at eq
  have fg : f*g.re = z := by simpa using congrArg re eq
  have nf := left_ne_zero_of_mul (fg.symm ▸ ne)
  have im0 : f*g.im = 0 := by simpa using congrArg im eq
  have rat : g = (g.re : Eisenstein) := by
    ext <;> simp [(mul_eq_zero.mp im0).resolve_left nf]
  have up := congrArg (r * ·) id
  rw [mul_add, mul_left_comm, hf, mul_neg, ← mul_assoc r, rat] at up
  refine ⟨g.re, -a.re, (r*b).re, fg, ?_⟩
  rw [neg_mul]
  simpa [hr] using congrArg re up

/-- One of the two coordinates must be an nth power, up to the indicated factors. -/
public theorem sparse (S : Solution) :
    ∃ i d : ℕ, 0 < d ∧
      (if S.e = 0 then S.A.natAbs else S.B.natAbs) =
        3^(S.e * (S.n-2)) * (S.n^i * d^S.n) := by
  let y := -((-1)^S.e * star S.α)
  have cxy : IsCoprime S.α y := by
    rcases S.case_e with e|e
    · simpa [y,e] using S.coprime.neg_right
    · simpa [y,e] using S.coprime
  let m := if S.e = 0 then -S.A else S.B
  have hf : sqrtm3^S.e * (S.α-y) = -((3^S.e * m : ℤ) : Eisenstein) := by
    rcases S.case_e with e|e <;>
      ext <;> simp [e, m, A, B, y, sqrtm3] <;> ring
  have eq : sqrtm3^S.e * (S.α^S.n - y^S.n) =
      -(((3^S.e)^(S.n-1) * S.s^S.n : ℤ) : Eisenstein) := by
    unfold y
    push_cast
    rw [S.odd.neg_pow, mul_pow, pow_right_comm, S.odd.neg_one_pow, ← star_pow, sub_neg_eq_add,
      ← pow_mul]
    exact S.eqn
  have hr : (sqrtm3^S.e).re = 1 := by
    rcases S.case_e with e|e <;> rw [e] <;> decide
  obtain ⟨g,a,b,fact,id⟩ := project cxy hr
    (mul_ne_zero (by positivity) (pow_ne_zero _ S.ne)) hf eq
  have pn : Prime (S.n : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using S.prime)
  have large := S.five
  have nd : ¬(S.n : ℤ) ∣ 3 := by
    exact_mod_cast show ¬ S.n ∣ 3 from fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have dn : (3:ℤ)^S.e ≠ 0 := by positivity
  obtain ⟨i,d,pos,out⟩ :=
    extract pn S.odd dn (pn.coprime_iff_not_dvd.mpr nd).symm.pow_left S.ne
      (dvd_mul_right ..) fact id
  rw [show S.n-1 = S.n-2+1 by omega, pow_succ', mul_assoc, ← pow_mul] at out
  refine ⟨i,d.natAbs,by omega,?_⟩
  have := congrArg Int.natAbs (mul_left_cancel₀ dn out)
  by_cases h : S.e = 0 <;> simpa [m,h,Int.natAbs_mul,Int.natAbs_pow] using this

end Solution
end OAI.NumberTheory.Beal.TwoCubes
