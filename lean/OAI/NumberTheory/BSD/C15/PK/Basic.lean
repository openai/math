module
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section
namespace OAI.NumberTheory.BSD.C15.PK

/-- Tags for the two coordinate pencils on a short Weierstrass curve.
`X` tests the x-coordinate (pole order 2); `Y`, y (pole order 3). -/
inductive Weier | X | Y deriving DecidableEq

def Weier.degree : Weier → ℕ
  | .X => 2
  | .Y => 3

@[simp] theorem Weier.degree_X : Weier.X.degree = 2 := rfl
@[simp] theorem Weier.degree_Y : Weier.Y.degree = 3 := rfl

theorem Weier.degree_pos (c : Weier) : 0 < c.degree := by cases c <;> decide
theorem Weier.degree_le (c : Weier) : c.degree ≤ 3 := by cases c <;> decide

section
variable {k A : Type*} [Sub A] [SMul k A]

/-- The linear form cutting out a projective coordinate value, with `none` for infinity. -/
def evalPencil (o : Option k) (p : Fin 2 → A) : A :=
  o.elim (p 0) (fun a => p 1 - a • p 0)

@[simp] theorem evalPencil_none (p : Fin 2 → A) :
    evalPencil (none : Option k) p = p 0 := rfl

@[simp] theorem evalPencil_some (a : k) (p : Fin 2 → A) :
    evalPencil (some a) p = p 1 - a • p 0 := rfl
end

/-- Section predicates. Invalid weights can have no sections. -/
structure Sections (W A : Type*) [AddCommMonoid W] [CommRing A] where
  Sec : W → A → Prop
  one : Sec 0 1
  add' : ∀ {a s t}, Sec a s → Sec a t → Sec a (s+t)
  neg' : ∀ {a s}, Sec a s → Sec a (-s)
  mul' : ∀ {a b s t}, Sec a s → Sec b t → Sec (a+b) (s*t)

variable {W A : Type*} [AddCommMonoid W] [CommRing A]

structure Test (S : Sections W A) where
  Kill : W → A → ℚ → Prop
  sec' : ∀ {a s u}, Kill a s u → S.Sec a s
  pos' : ∀ {a s u}, Kill a s u → 0 < u
  kill_zero : ∀ {a u}, S.Sec a 0 → 0 < u → Kill a 0 u
  mono' : ∀ {a s u v}, Kill a s u → u ≤ v → Kill a s v
  mul' : ∀ {a b s t u}, Kill a s u → S.Sec b t → Kill (a+b) (s*t) u
  add' : ∀ {a s t u v}, Kill a s u → Kill a t v → Kill a (s+t) (u+v)
  kill_pow_iff : ∀ {a s u} {n : ℕ}, S.Sec a s → 0 < n →
    (Kill (n • a) (s^n) u ↔ Kill a s (↑n * u))

variable {S : Sections W A} {a b : W} {s t : A}

/-! ### Section calculus -/

namespace Sections

lemma Sec.congr (hs : S.Sec a s) (hd : a = b) (he : s = t) : S.Sec b t := hd ▸ he ▸ hs

lemma Sec.add (hs : S.Sec a s) (ht : S.Sec a t) : S.Sec a (s+t) := S.add' hs ht

lemma Sec.neg (hs : S.Sec a s) : S.Sec a (-s) := S.neg' hs

lemma Sec.sub (hs : S.Sec a s) (ht : S.Sec a t) : S.Sec a (s-t) := by
  simpa only [sub_eq_add_neg] using hs.add ht.neg

lemma Sec.zero (hs : S.Sec a s) : S.Sec a 0 := (hs.sub hs).congr rfl (sub_self _)

lemma Sec.mul (hs : S.Sec a s) (ht : S.Sec b t) : S.Sec (a+b) (s*t) := S.mul' hs ht

lemma Sec.mul_const (hs : S.Sec a s) (ht : S.Sec 0 t) : S.Sec a (s*t) :=
  (hs.mul ht).congr (add_zero _) rfl

lemma Sec.const_mul (ht : S.Sec a t) (hs : S.Sec 0 s) : S.Sec a (s*t) :=
  (hs.mul ht).congr (zero_add _) rfl

lemma Sec.pow (hs : S.Sec a s) (n : ℕ) : S.Sec (n • a) (s^n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact S.one
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul hs

lemma Sec.pow_const (hs : S.Sec 0 s) (n : ℕ) : S.Sec 0 (s^n) :=
  (hs.pow n).congr (smul_zero _) rfl

lemma Sec.sum {ι : Type*} (h0 : S.Sec a 0) {l : Finset ι} {f : ι → A}
    (hf : ∀ i ∈ l, S.Sec a (f i)) : S.Sec a (∑ i ∈ l, f i) :=
  Finset.sum_induction _ (S.Sec a) (fun _ _ => Sec.add) h0 hf

variable (S)

lemma zero : S.Sec 0 0 := S.one.zero

lemma natCast (n : ℕ) : S.Sec 0 n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact S.zero
  | succ _ ih => rw [Nat.cast_succ]; exact ih.add S.one

lemma intCast (n : ℤ) : S.Sec 0 n := by
  cases n with
  | ofNat n => simpa using S.natCast n
  | negSucc n => simpa using (S.natCast (n+1)).neg

end Sections

/-! ### Test calculus -/

variable {T : Test S} {u v : ℚ}

namespace Test.Kill

lemma sec (h : T.Kill a s u) : S.Sec a s := T.sec' h

lemma pos (h : T.Kill a s u) : 0 < u := T.pos' h

lemma mono (h : T.Kill a s u) (e : u ≤ v) : T.Kill a s v := T.mono' h e

lemma congr (h : T.Kill a s u) (hd : a = b) (he : s = t) : T.Kill b t u := hd ▸ he ▸ h

lemma mul (hs : T.Kill a s u) (ht : S.Sec b t) : T.Kill (a+b) (s*t) u := T.mul' hs ht

lemma mul_left (ht : T.Kill b t u) (hs : S.Sec a s) : T.Kill (a+b) (s*t) u :=
  (ht.mul hs).congr (add_comm ..) (mul_comm ..)

lemma mul_const (hs : T.Kill a s u) (ht : S.Sec 0 t) : T.Kill a (s*t) u :=
  (hs.mul ht).congr (add_zero _) rfl

lemma const_mul (ht : T.Kill a t u) (hs : S.Sec 0 s) : T.Kill a (s*t) u :=
  (ht.mul_left hs).congr (zero_add _) rfl

lemma neg (hs : T.Kill a s u) : T.Kill a (-s) u :=
  (hs.const_mul S.one.neg).congr rfl (neg_one_mul _)

lemma add (hs : T.Kill a s u) (ht : T.Kill a t v) : T.Kill a (s+t) (u+v) := T.add' hs ht

lemma sub (hs : T.Kill a s u) (ht : T.Kill a t v) : T.Kill a (s-t) (u+v) :=
  (hs.add ht.neg).congr rfl (sub_eq_add_neg ..).symm

lemma pow {n : ℕ} (hs : T.Kill a s (↑n * u)) : T.Kill (n • a) (s^n) u :=
  (T.kill_pow_iff hs.sec (by
    by_contra! hn
    have := hs.pos
    rw [show n = 0 from le_antisymm hn (Nat.zero_le _), Nat.cast_zero, zero_mul] at this
    exact lt_irrefl _ this)).mpr hs

lemma root {n : ℕ} (hs : T.Kill (n • a) (s^n) u) (h : S.Sec a s) (hn : 0 < n) :
    T.Kill a s (↑n * u) := (T.kill_pow_iff h hn).mp hs

end Test.Kill

/-! ### Binary determinants -/

variable {p m n : Fin 2 → A}

def bracket (p m : Fin 2 → A) : A := p 0 * m 1 - p 1 * m 0

def fermat (q : ℕ) (p : Fin 2 → A) : A := bracket p (p^q)

lemma bracket_swap (p m : Fin 2 → A) : bracket p m = -bracket m p := by
  unfold bracket; ring

lemma bracket_trans (p m n : Fin 2 → A) (i : Fin 2) :
    bracket p m * n i + bracket m n * p i = bracket p n * m i := by
  rcases show i = 0 ∨ i = 1 by omega with h | h <;> subst i <;> unfold bracket <;> ring

/-- If two bracket edges are killed, the third edge times either middle
coordinate is killed, at the sum of exponents. Removing that coordinate will
use joint injectivity and the width condition. -/
lemma Test.Kill.triangle {c : W} (hl : T.Kill (a+b) (bracket p m) u)
    (hr : T.Kill (b+c) (bracket m n) v)
    (hp : ∀ i, S.Sec a (p i)) (hn : ∀ i, S.Sec c (n i)) (i : Fin 2) :
    T.Kill ((a+c)+b) (bracket p n * m i) (u+v) := by
  exact ((hl.mul (hn i)).add ((hr.mul (hp i)).congr (by ac_rfl) rfl)).congr
    (by ac_rfl) (bracket_trans ..)

lemma Test.Kill.swap (h : T.Kill (a+b) (bracket p m) u) :
    T.Kill (b+a) (bracket m p) u := h.neg.congr (add_comm ..) (bracket_swap ..).symm

/-- A pair of sections in a common degree. -/
def Sections.Pair (S : Sections W A) (a : W) (p : Fin 2 → A) : Prop := ∀ i, S.Sec a (p i)

namespace Sections

lemma Pair.pow (hp : S.Pair a p) (q : ℕ) : S.Pair (q • a) (p^q) :=
  fun i => (hp i).pow q

lemma Pair.bracket (hp : S.Pair a p) (hm : S.Pair b m) : S.Sec (a+b) (bracket p m) :=
  ((hp 0).mul (hm 1)).sub ((hp 1).mul (hm 0))

lemma Pair.fermat (hp : S.Pair a p) (q : ℕ) :
    S.Sec (a + q • a) (fermat q p) := hp.bracket (hp.pow q)

lemma Sec.add_pow_prime {q : ℕ} (hs : S.Sec a s) (ht : S.Sec a t) (hq : q.Prime) :
    ∃ z, S.Sec (q • a) z ∧ (s+t)^q = s^q + t^q + q*z := by
  refine ⟨_, ?_, add_pow_prime_eq' hq _ _⟩
  refine (hs.pow q).zero.sum fun k hk => ?_
  have h := ((hs.pow k).mul (ht.pow (q-k))).mul_const (S.natCast (q.choose k / q))
  rw [← add_smul, Nat.add_sub_of_le (Finset.mem_Ioo.mp hk).2.le] at h
  exact h

lemma Sec.sub_pow_prime {q : ℕ} (hs : S.Sec a s) (ht : S.Sec a t) (hq : q.Prime) :
    ∃ z, S.Sec (q • a) z ∧ s^q - t^q = (s-t)^q + q*z := by
  obtain ⟨z, hz, h⟩ := (hs.sub ht).add_pow_prime ht hq
  rw [sub_add_cancel] at h
  exact ⟨z, hz, sub_eq_iff_eq_add.mpr (h.trans (add_right_comm ..))⟩

lemma Pair.frobenius {q : ℕ} (hp : S.Pair a p) (hm : S.Pair b m) (hq : q.Prime) :
    ∃ z, S.Sec (q • (a+b)) z ∧ PK.bracket (p^q) (m^q) = (PK.bracket p m)^q + q*z := by
  simpa only [PK.bracket, Pi.pow_apply, mul_pow] using
    ((hp 0).mul (hm 1)).sub_pow_prime ((hp 1).mul (hm 0)) hq

end Sections

/-- Carry a bracket edge across a Frobenius. The extra exponent pays for
the prime itself (applied with local duration at most `v*log q`). -/
lemma Test.Kill.frobenius {q : ℕ} (hq : q.Prime) (h : T.Kill (a+b) (bracket p m) (↑q * u))
    (hp : S.Pair a p) (hm : S.Pair b m) (hqK : T.Kill 0 (q:A) v) :
    T.Kill (q • a + q • b) (bracket (p^q) (m^q)) (u+v) := by
  obtain ⟨z, hz, he⟩ := hp.frobenius hm hq
  rw [← smul_add, he]
  exact h.pow.add ((hqK.mul hz).congr (zero_add _) rfl)

end OAI.NumberTheory.BSD.C15.PK
