module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Basic

/-! # Restricted power of a derivation -/

@[expose] public section

namespace Derivation

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

lemma iterate_prime_mul (D : Derivation ℤ R R) (hp : (p : R) = 0) (x y : R) :
    D^[p] (x * y) = x * D^[p] y + y * D^[p] x := by
  let l : AddMonoid.End (R → R → R) := .mk' (fun f a b => f a (D b)) (fun _ _ => rfl)
  let r : AddMonoid.End (R → R → R) := .mk' (fun f a b => f (D a) b) (fun _ _ => rfl)
  let m := fun a b : R => a * b
  have eq (n : ℕ) (a b : R) : ((l+r)^n) m a b = D^[n] (a*b) := by
    induction n generalizing a b with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Function.iterate_succ_apply, D.leibniz, iterate_map_add]
      exact (congrArg₂ (· + ·) (ih a (D b)) (ih (D a) b)).trans (by simp [mul_comm])
  rw [← eq]
  have add : (l + r)^p = l^p + r^p := by
    nontriviality (AddMonoid.End (R → R → R))
    have char : CharP (AddMonoid.End (R → R → R)) p := by
      apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
      ext
      simp [hp]
    exact add_pow_char_of_commute p (show Commute l r from rfl)
  rw [add]
  have hl (n : ℕ) (b : R) : (l^n) m x b = x * D^[n] b := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih => rw [pow_succ']; exact ih (D b)
  have hr (n : ℕ) (a : R) : (r^n) m a y = D^[n] a * y := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [pow_succ']; exact ih (D a)
  exact congrArg₂ (· + ·) (hl p y) ((hr p x).trans (mul_comm ..))

/-- Restricted power, i.e. p-fold iterate. -/
def frobIter (D : Derivation ℤ R R) (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) :
    Derivation ℤ R R :=
  mk' (AddMonoidHom.toIntLinearMap (.mk' (D^[p]) (iterate_map_add D p))) (D.iterate_prime_mul hp)

variable (D : Derivation ℤ R R) (hp : (p : R) = 0)

lemma frobIter_apply (x : R) : D.frobIter p hp x = D^[p] x := rfl

lemma frobIter_map {S : Type*} [CommRing S] (E : Derivation ℤ S S) (hp' : (p : S) = 0)
    (φ : R →+* S) (h : ∀ x, E (φ x) = φ (D x)) (x : R) :
    E.frobIter p hp' (φ x) = φ (D.frobIter p hp x) :=
  (Function.Semiconj.iterate_right (fun y => (h y).symm) p x).symm

lemma frobIter_of_zero {x : R} (h : D x = 0) : D.frobIter p hp x = 0 := by
  rw [frobIter_apply]
  have pos := (Fact.out (p := p.Prime)).pos
  rw [← Nat.succ_pred_eq_of_pos pos, Function.iterate_succ_apply, h, iterate_map_zero]

lemma frobIter_smul {c : R} (hc : D c = 0) :
    (c • D).frobIter p hp = c^p • D.frobIter p hp := by
  have eq (x : R) (n : ℕ) : (c • D : Derivation ℤ R R)^[n] x = c^n * D^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [hc, pow_succ, mul_assoc]
  exact Derivation.ext (fun x => eq x p)

end Derivation
