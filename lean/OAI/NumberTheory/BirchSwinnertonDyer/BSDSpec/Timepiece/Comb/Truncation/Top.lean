module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Truncation.Truncation
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Top power computation

Path with k prepended edges and a short last edge, variables z of max degree n
on each prepended edge and m on the last. Here m < n, n is a power of p.
This file has the induction step computing the top power of the endpoint difference:
power k*n+m is k! times the top monomial.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace Truncation

section Ring
variable {A : Type*} [Ring A]

/--
Calculate at top degree or higher.

r stands for the path slot map, b the variable for the first edge,
a the tail endpoint difference, c the new endpoint difference.
-/
private lemma high_power {a b c r : A} {k n : ℕ}
    (va : r*a^((k+1)*n) = 0) (vb : r*b^(n+1) = 0)
    (ab : Commute a b) (form : c = a + b*(1+a))
    (frob : c^n = a^n + (b^n + b^n*a^n)) (t : ℕ) :
    r*c^((k+1)*n+t) = (k+1) • (r*b^n*a^(k*n+t)) := by
  -- After b^n, factors of c become factors of a
  have step (x : ℕ) : r*b^n*a^x*c = r*b^n*a^(x+1) := by
    rw [form, mul_add, ← mul_assoc _ b, mul_assoc _ (a^x) b, (ab.pow_left x).eq,
      ← mul_assoc _ b, mul_assoc r (b^n) b, ← pow_succ, vb, zero_mul, zero_mul, add_zero,
      mul_assoc, pow_succ]
  have slide (x y : ℕ) : r*b^n*a^x*c^y = r*b^n*a^(x+y) := by
    induction y with
    | zero => simp
    | succ y ih => rw [pow_succ, ← mul_assoc, ih, step, add_assoc]
  have swap (x : ℕ) : r*a^x*b^n = r*b^n*a^x := by
    rw [mul_assoc, ((ab.pow_left _).pow_right _).eq, mul_assoc]
  -- Expand j copies of c^n; each choice of one factor to supply b^n contributes.
  have main (i j : ℕ) (h : i+j = k+1) :
      r*a^(i*n)*c^(j*n+t) = j • (r*b^n*a^(k*n+t)) := by
    induction j generalizing i with
    | zero =>
      have : i = k+1 := by omega
      rw [this, va, zero_mul, zero_smul]
    | succ j ih =>
      have one : r*a^(i*n)*b^n*c^(j*n+t) = r*b^n*a^(k*n+t) := by
        rw [swap, slide, ← add_assoc, ← add_mul, show i+j=k by omega]
      have extra : r*a^(i*n)*(b^n*a^n)*c^(j*n+t) = 0 := by
        rw [← mul_assoc _ (b^n), swap, mul_assoc _ _ (a^n), ← pow_add, slide, ← swap]
        rw [← add_assoc, ← Nat.succ_mul, ← add_mul, show i.succ + j = k+1 by omega,
          pow_add, ← mul_assoc r, va, zero_mul, zero_mul]
      rw [show j.succ*n+t = n+(j*n+t) by rw [Nat.succ_mul]; omega, pow_add, frob, ← mul_assoc,
        mul_add, mul_add, add_mul, add_mul, one, extra, add_zero, mul_assoc r, ← pow_add,
        ← Nat.succ_mul, ih i.succ (by omega), succ_nsmul]
  simpa using main 0 (k+1) (by omega)

end Ring

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}
variable {I : Type}

/-- Top calculation on a slot R, endpoint difference a. -/
structure Top (R a : LM I (End X)) (L : List (LM I (End X) × ℕ))
    (n m k : ℕ) : Prop where
  eq : R*a^(k*n+m) = k.factorial • (R * mono L (largest L))
  van : R*a^(k*n+m+1) = 0

namespace Top

variable {T R a b c : LM I (End X)} {L : List (LM I (End X) × ℕ)}
    {n m k : ℕ} {p : Nat.Primes}

lemma single (n : ℕ) (h : R*a^(m+1) = 0) : Top R a [(a,m)] n m 0 where
  eq := by
    change _ = _ • (_ * (a^m * 1))
    simp
  van := by simpa

/-- Prepend variable b. -/
lemma cons (tail : Top T a L n m k)
    (rt : R*T = R) (rb : R*b^n*T = R*b^n)
    (vb : R*b^(n+1) = 0)
    (ab : Commute a b) (chain : 1+c = (1+b)*(1+a))
    (hk : ((p : ℕ) : End X) = 0)
    (hn : ∃ j : ℕ, n = (p : ℕ)^j)
    (hm : m < n) :
    Top R c ((b,n)::L) n m (k+1) := by
  have form : c = a + b*(1+a) := by
    rw [add_mul, one_mul, add_assoc] at chain
    exact add_left_cancel chain
  have fr (x : LM I (End X)) : (1+x)^n = 1+x^n := by
    obtain ⟨j, rfl⟩ := hn
    have e := difference_frobenius p (LM.natCast_eq_zero _ hk) (1+x) j
    rw [add_sub_cancel_left] at e
    rw [e, add_sub_cancel]
  have frob : c^n = a^n + (b^n + b^n*a^n) := by
    have comm : Commute (1+b) (1+a) :=
      (Commute.one_left _).add_left ((Commute.one_right _).add_right ab.symm)
    apply add_left_cancel (a := (1 : LM I (End X)))
    rw [← fr, chain, comm.mul_pow, fr, fr, add_mul, one_mul, mul_add, mul_one, add_assoc]
  have va : R*a^((k+1)*n) = 0 := by
    rw [← rt, mul_assoc, vanish_power tail.van (by rw [Nat.succ_mul]; omega), mul_zero]
  constructor
  · change _ = (k+1).factorial • (R * (b^n * mono L (largest L)))
    rw [high_power va vb ab form frob, ← rb, mul_assoc _ T, tail.eq,
      mul_smul_comm, ← mul_assoc _ T, rb, mul_assoc, Nat.factorial_succ, mul_smul]
  · rw [add_assoc, high_power va vb ab form frob, ← rb, mul_assoc _ T,
      ← add_assoc, tail.van, mul_zero, smul_zero]

private lemma factorial_unit {p : Nat.Primes} {A : Type*} [Ring A]
    (hk : ((p : ℕ) : A) = 0) (hk' : k < (p : ℕ)) :
    IsUnit (k.factorial : A) := by
  have hz : IsUnit (k.factorial : ZMod p) :=
    (ZMod.isUnit_iff_coprime ..).mpr (p.prop.coprime_factorial_of_lt hk').symm
  simpa using hz.map (ZMod.castHom (ringChar.dvd hk) A)

variable {A P : Laurent.Space I X}

lemma detect
    (top : Top R a L n m k) (laurent : Presentation A P L) (ker : Kernel A R L)
    (hk : ((p : ℕ) : End X) = 0) (hk' : k < (p : ℕ))
    {x : Series I X} (hx : x ∈ P)
    (he : (R*a^(k*n+m)).act x = 0) : x = 0 := by
  obtain ⟨u, hu⟩ := (factorial_unit (LM.natCast_eq_zero (I := I) _ hk) hk').exists_left_inv
  apply laurent.basis.test ker hx (largest L)
  rw [← one_mul (R * _), ← hu, mul_assoc, ← nsmul_eq_mul, ← top.eq,
    LM.act_mul, he, map_zero]

/-- Independence through degree k*n+m along the endpoint variable. -/
lemma independent (top : Top R a L n m k)
    (laurent : Presentation A P L) (ker : Kernel A R L)
    (hk : ((p : ℕ) : End X) = 0) (hk' : k < (p : ℕ))
    (pres : R*a*R = R*a)
    {g : Fin (k*n+m+1) → Series I X} (hg : ∀ i, g i ∈ P)
    (he : R.act (orbitSum a g) = 0) :
    ∀ i, g i = 0 :=
  orbitSum_independent (· ∈ P) pres top.van (fun _ => top.detect laurent ker hk hk') hg he

end Top
end Truncation
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
