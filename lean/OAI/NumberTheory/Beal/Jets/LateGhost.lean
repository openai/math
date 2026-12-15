module

public import OAI.NumberTheory.ABC.Witt.Shape
public import OAI.NumberTheory.ABC.Witt.Eval
import Mathlib.RingTheory.WittVector.Identities

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

/-- R / k. -/
def Red (k : ℕ) (R : Type) [CommRing R] := R ⧸ Ideal.span {(k : R)}
deriving CommRing

namespace Red

variable {R : Type} [CommRing R]
variable (k : ℕ)

def mk : R →+* Red k R := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk k (R := R)) := Ideal.Quotient.mk_surjective

variable {k}

instance [Finite R] : Finite (Red k R) := Finite.of_surjective _ (surj k)

@[simp] lemma mk_eq_zero {x : R} : mk k x = 0 ↔ (k : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_dvd ..

@[simp] lemma cast_self : (k : Red k R) = 0 := by
  rw [← map_natCast (mk k), mk_eq_zero]

end Red
end OAI.NumberTheory.Beal.Jets

namespace OAI.NumberTheory.ABC.Witt.W
open OAI.NumberTheory.Beal.Jets

variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

lemma map_surj (f : R →+* T) (hf : Function.Surjective f) :
    Function.Surjective (map (p := p) (s := n) f) := by
  intro x
  refine ⟨⟨fun j => Function.surjInv hf (x.slot j)⟩, ext (fun _ => Function.surjInv_eq ..)⟩

lemma slot_p_pow (hp : (p : R) = 0) (i : ℕ) (j : Fin n) :
    ((p : W p n R)^i).slot j = if j.val = i then 1 else 0 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim ..
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← map_natCast ofFull, ← map_pow, slot_ofFull]
  split
  · subst i; exact WittVector.coeff_p_pow ..
  · rename_i h; exact WittVector.coeff_p_pow_eq_zero _ _ h

lemma p_pow_final (hp : (p : R) = 0) :
    (p : W p (n+1) R)^n = final 1 :=
  ext (slot_p_pow hp _)

lemma cast_p_pow (hp : (p : R) = 0) :
    ((p^n : ℕ) : W p n R) = 0 := by
  ext j
  rw [Nat.cast_pow, slot_p_pow hp, slot_zero, ite_eq_right j.isLt.ne]

private lemma ker_late (h : n ≤ m+1) :
    RingHom.ker ((map (Red.mk p)).comp (trunc h)) ≤
      RingHom.ker ((Red.mk (p^n)).comp (ghost (p := p) (R := R))) := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
  rw [Red.mk_eq_zero, Nat.cast_pow, ghost_def]
  refine Finset.dvd_sum fun i _ => ?_
  by_cases hi : i.val < n
  · have hh := congrArg (fun y => y.slot (⟨_,hi⟩ : Fin n)) hx
    rw [slot_map, slot_trunc, slot_zero, Red.mk_eq_zero] at hh
    have hl : m - i.val < p ^ (m - i.val) :=
      Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt
    refine (pow_dvd_pow _ (show n ≤ i.val + p ^ (m - i.val) by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hh _)
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt hi)) _

/-- m-th ghost, from length n over R/p into R/p^n. -/
def late (h : n ≤ m+1) : W p n (Red p R) →+* Red (p^n) R :=
  RingHom.liftOfSurjective ((map (Red.mk p)).comp (trunc h))
    ((map_surj _ (Red.surj _)).comp (trunc_surjective h))
    ⟨_, ker_late h⟩

lemma late_trunc (h : n ≤ m+1) (x : W p (m+1) R) :
    late h (map (Red.mk p) (trunc h x)) = Red.mk (p^n) (ghost x) :=
  RingHom.liftOfSurjective_comp_apply ..

lemma late_teich (h : n ≤ m+1) (x : R) :
    late (p := p) h (teich (Red.mk p x)) = Red.mk (p^n) (x ^ (p^m)) := by
  simpa using late_trunc (p := p) h (teich x)

/-- The kernel dropping to length n over R/p lies in a Teichmüller ideal,
if a sufficiently high p-th root divides p. -/
lemma teich_dvd_of_reduction {r : R} (hr : r ^ (p^n) ∣ (p : R))
    (x : W p n R) (hx : map (Red.mk p) x = 0) : teich r ∣ x := by
  have hd (i : Fin n) : r ^ (p^i.val) ∣ x.slot i := by
    refine (pow_dvd_pow _ (Nat.pow_le_pow_right (Fact.out (p := p.Prime)).pos i.isLt.le)).trans
      (hr.trans ?_)
    rw [← Red.mk_eq_zero, ← slot_map, hx, slot_zero]
  choose y hy using hd
  refine ⟨mk y, ?_⟩
  ext
  rw [slot_teich_mul]
  exact hy _

end OAI.NumberTheory.ABC.Witt.W
