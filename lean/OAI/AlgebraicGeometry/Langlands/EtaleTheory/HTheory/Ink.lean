module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shared
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerCalc
import Mathlib.Algebra.Algebra.Rat

/-!
# Mixed divisor numbers by polarization

`Ink`: a matched pair of divisor expressions (without carrying their
specific syntax in proofs). On each homogeneous piece, if the traces
of all ample powers agree rationally, then so do traces of arbitrary
expressions. We use first-coefficient interpolation for polarization.

-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {R S : Type} [Field R] [Field S]

section Poly

open Polynomial

private def cap (A : GAlg R) {i j k : ℕ} (e : i+j=k)
    (f : A k →ₗ[R] R) (x : A j) : A i →ₗ[R] R :=
  f.comp ((A.cup e).flip x)

variable (A : GAlg R) (x y : A 2)

private def binom : ∀ n, (A (2*n) →ₗ[R] R) → R[X]
  | 0, f => C (f A.one)
  | n+1, f => binom n (cap A (Nat.mul_succ ..).symm f x) +
    X * binom n (cap A (Nat.mul_succ ..).symm f y)

private lemma binom_eval (n : ℕ) (f : A (2*n) →ₗ[R] R) (t : R) :
    (binom A x y n f).eval t = f (A.pow (x + t • y) n) := by
  induction n with
  | zero => exact eval_C
  | succ n ih =>
    rw [binom,eval_add,eval_mul,eval_X,ih,ih,GAlg.pow_succ]
    simp [cap]

private lemma binom_zero (n : ℕ) (f : A (2*n) →ₗ[R] R) :
    (binom A x y n f).coeff 0 = f (A.pow x n) := by
  simpa [coeff_zero_eq_eval_zero] using binom_eval A x y n f 0


private lemma binom_one (n : ℕ) (f : A (2*(n+1)) →ₗ[R] R) :
    (binom A x y (n+1) f).coeff 1 =
      (n+1:ℕ) * f (A.cup (Nat.mul_succ ..).symm (A.pow x n) y) := by
  induction n with
  | zero =>
    rw [binom,coeff_add,coeff_X_mul _ 0,binom_zero,binom]
    simp [cap]
  | succ n ih =>
    rw [binom,coeff_add,coeff_X_mul _ 0,binom_zero,ih]
    simp only [cap,LinearMap.comp_apply,LinearMap.flip_apply]
    rw [GAlg.pow_succ,GAlg.cup_assoc _ _ _ rfl,GAlg.cup_assoc _ _ _ rfl,
      GAlg.comm_divisor _ _ y x,Nat.cast_add (n+1) 1, Nat.cast_one,add_mul]
    rw [one_mul]

end Poly

def RatPair (r : R) (s : S) : Prop := ∃ q : ℚ, r = q ∧ s = q

namespace RatPair


lemma zero : RatPair (0:R) (0:S) := ⟨0,by simp,by simp⟩

lemma rat (q : ℚ) : RatPair (q:R) (q:S) := ⟨q,rfl,rfl⟩

variable [CharZero R] [CharZero S] {r r' : R} {s s' : S}
lemma add : RatPair r s → RatPair r' s' → RatPair (r+r') (s+s') := by
  rintro ⟨q,rfl,rfl⟩ ⟨t,rfl,rfl⟩
  exact ⟨q+t,by simp,by simp⟩


lemma sub : RatPair r s → RatPair r' s' → RatPair (r-r') (s-s') := by
  rintro ⟨q,rfl,rfl⟩ ⟨t,rfl,rfl⟩
  exact ⟨q-t,by simp,by simp⟩

lemma mul : RatPair r s → RatPair r' s' → RatPair (r*r') (s*s') := by
  rintro ⟨q,rfl,rfl⟩ ⟨t,rfl,rfl⟩
  exact ⟨q*t,by simp,by simp⟩

lemma div : RatPair r s → RatPair r' s' → RatPair (r/r') (s/s') := by
  rintro ⟨q,rfl,rfl⟩ ⟨t,rfl,rfl⟩
  exact ⟨q/t,by simp,by simp⟩

open Polynomial

private lemma eq_cast {p : R[X]} {q : ℚ[X]} (h : ∀ n : ℕ, p.eval (n:R) = q.eval (n:ℚ)) :
    ∀ i, p.coeff i = q.coeff i := by
  have e : p = q.map (algebraMap ℚ R) := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R:=R))).mono ?_
    rintro _ ⟨n,rfl⟩
    show p.eval (n:R) = _
    rw [h]
    simpa using (eval_map_apply (p:=q) (algebraMap ℚ R) (n:ℚ)).symm
  simp [e]

private lemma projected (p : R[X]) (f : R →ₗ[ℚ] ℚ) :
    ∃ q : ℚ[X], ∀ n : ℕ, q.eval (n:ℚ) = f (p.eval (n:R)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h k =>
    obtain ⟨a,h⟩ := h
    obtain ⟨b,k⟩ := k
    exact ⟨a+b,by simp [h,k]⟩
  | monomial j a =>
    refine ⟨monomial j (f a), fun n => ?_⟩
    simpa [Algebra.smul_def,eval_monomial,mul_comm] using (f.map_smul ((n:ℚ)^j) a).symm

lemma coeff {p : R[X]} {q : S[X]} (h : ∀ n : ℕ, RatPair (p.eval (n:R)) (q.eval (n:S)))
    (i : ℕ) : RatPair (p.coeff i) (q.coeff i) := by
  obtain ⟨f,hf⟩ := (Algebra.linearMap ℚ R).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ R).injective)
  obtain ⟨t,ht⟩ := projected p f
  have e (n : ℕ) :
      p.eval (n:R) = t.eval (n:ℚ) ∧ q.eval (n:S) = t.eval (n:ℚ) := by
    obtain ⟨r,a,b⟩ := h n
    rw [ht,a,b,show f (r:R) = r by simpa using LinearMap.congr_fun hf r]
    exact ⟨rfl,rfl⟩
  exact ⟨t.coeff i,eq_cast (fun n => (e n).1) i,eq_cast (fun n => (e n).2) i⟩

lemma polar {A : GAlg R} {B : GAlg S} {x y} {a b} {n : ℕ}
    (f : A (2*(n+1)) →ₗ[R] R) (g : B (2*(n+1)) →ₗ[S] S)
    (h : ∀ m : ℕ, RatPair (f (A.pow (x + m • y) (n+1))) (g (B.pow (a + m • b) (n+1)))) :
    RatPair (f (A.cup (Nat.mul_succ ..).symm (A.pow x n) y))
      (g (B.cup (Nat.mul_succ ..).symm (B.pow a n) b)) := by
  have := coeff (p:=binom A x y _ f) (q:=binom B a b _ g)
    (by simpa [binom_eval,Nat.cast_smul_eq_nsmul]) 1
  rw [binom_one,binom_one] at this
  have h1 : RatPair ((n+1:ℕ):R) ((n+1:ℕ):S) := by simpa using rat (R:=R) (S:=S) (n+1)
  have h2 := this.div h1
  rwa [mul_div_cancel_left₀ _ (by exact_mod_cast Nat.succ_ne_zero n),
    mul_div_cancel_left₀ _ (by exact_mod_cast Nat.succ_ne_zero n)] at h2

end RatPair

variable {K : Type} [Field K] (T : HTheory K R) (U : HTheory K S)
  (X : Over (spec K))

inductive Ink : ∀ {i : ℕ}, T.H X i → U.H X i → Prop
 | one : Ink (T.H X).one (U.H X).one
 | zero (i : ℕ) : Ink (i:=i) 0 0
 | add {i : ℕ} {x y a b} : Ink (i:=i) x a → Ink y b → Ink (x+y) (a+b)
 | smul {i : ℕ} {x a} : Ink (i:=i) x a → ∀ q : ℚ, Ink ((q:R) • x) ((q:S) • a)
 | tint {i j} {x a} : Ink x a → ∀ (e : i+2=j) l,
     Ink ((T.H X).cup e x (T.c X l)) ((U.H X).cup e a (U.c X l))

namespace Ink

lemma power (l : Pic X.left) (n : ℕ) :
    Ink T U X ((T.H X).pow (T.c X l) n) ((U.H X).pow (U.c X l) n) := by
  induction n with
  | zero => exact .one
  | succ n ih => exact ih.tint (Nat.mul_succ ..).symm l

variable {T U X} {Y : Over (spec K)} {i j k : ℕ} {x : T.H X i} {a : U.H X i}

lemma cup (h : Ink T U X x a) {y b} (v : Ink T U X y b) (e : i+j=k) :
    Ink T U X ((T.H X).cup e x y) ((U.H X).cup e a b) := by
  induction v generalizing k with
  | one =>
    subst k
    simpa
  | zero => simpa using (zero (T:=T) (U:=U) (X:=X) k)
  | add _ _ s t =>
    rw [map_add,map_add]
    exact (s e).add (t e)
  | smul _ q ih =>
    rw [map_smul,map_smul]
    exact (ih e).smul q
  | tint _ d l ih =>
    rw [← GAlg.cup_assoc _ rfl (by omega),← GAlg.cup_assoc _ rfl (by omega)]
    exact (ih rfl).tint _ l

lemma pull (h : Ink T U X x a) (t : T.Basic) (u : U.Basic)
    (s : SP X) (s' : SP Y) (f : Y ⟶ X) :
    Ink T U Y (T.pull f _ x) (U.pull f _ a) := by
  induction h with
  | one => simp; exact .one
  | zero => simp; exact .zero _
  | add _ _ g h => simp; exact g.add h
  | smul _ _ ih => simp; exact ih.smul _
  | tint _ d l ih =>
    rw [GAlg.Hom.map_cup,GAlg.Hom.map_cup,t.pull_c s' s,u.pull_c s' s]
    exact ih.tint _ _

variable [CharZero R] [CharZero S]

private def powTo (T : HTheory K R) (l : Pic X.left) {n : ℕ} (e : 2*n=i) : T.H X i :=
  e ▸ (T.H X).pow (T.c X l) n

private lemma ratAux (h : Ink T U X x a)
    (P : Pic X.left → Prop)
    (cone : ∀ {l k}, P l → P k → ∀ n : ℕ, P (l + n • k))
    (span : ∀ l, ∃ p q, P p ∧ P q ∧ l = p-q)
    (f : T.H X i →ₗ[R] R) (g : U.H X i →ₗ[S] S)
    (trace : ∀ {l}, P l → ∀ n (e : 2*n=i),
      RatPair (f (powTo T l e)) (g (powTo U l e))) :
    RatPair (f x) (g a) := by
  induction h with
  | one =>
    obtain ⟨_,_,hp,_⟩ := span 0
    exact trace hp 0 rfl
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ s t =>
    rw [map_add,map_add]
    exact (s f g trace).add (t f g trace)
  | smul _ q ih =>
    rw [map_smul,map_smul]
    exact (RatPair.rat q).mul (ih f g trace)
  | @tint i j x a _ e l ih =>
    apply ih (cap _ e f (T.c X l)) (cap _ e g (U.c X l))
    rintro k hk n rfl
    obtain rfl : 2*(n+1) = j := by omega
    have test l (hl : P l) :
        RatPair (f ((T.H X).cup e ((T.H X).pow (T.c X k) n) (T.c X l)))
          (g ((U.H X).cup e ((U.H X).pow (U.c X k) n) (U.c X l))) := by
      apply RatPair.polar f g
      intro m
      simpa [powTo] using trace (cone hk hl m) (n+1) rfl
    obtain ⟨p,q,hp,hq,rfl⟩ := span l
    simpa [powTo,cap] using (test p hp).sub (test q hq)

lemma numbers {x a} (h : Ink T U X x a)
    (P : Pic X.left → Prop)
    (cone : ∀ {l k}, P l → P k → ∀ n : ℕ, P (l + n • k))
    (span : ∀ l, ∃ p q, P p ∧ P q ∧ l = p-q)
    (trace : ∀ {l}, P l →
      RatPair (T.integral X i ((T.H X).pow (T.c X l) i))
        (U.integral X i ((U.H X).pow (U.c X l) i))) :
    RatPair (T.integral X i x) (U.integral X i a) := by
  apply h.ratAux P cone span
  intro l hl n e
  obtain rfl : n = i := by omega
  exact trace hl

end Ink
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
