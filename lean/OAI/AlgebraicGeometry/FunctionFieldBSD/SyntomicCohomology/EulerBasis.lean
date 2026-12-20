module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBBasis
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DerScale
import Mathlib.Data.Nat.Factorial.NatCast

/-!
# Constants for an Euler derivation

If a ring has an Euler derivation whose p-th power is itself,
then the ring is free on the expected basis over the constants.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn

open Function

variable {R : Type*} [CommRing R]

def constants (D : Derivation ℤ R R) : Subring R where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' := by intros x y hx hy; exact (map_add D x y).trans (by rw [hx, hy, add_zero])
  neg_mem' := by intros x hx; exact (map_neg D x).trans (by rw [hx,neg_zero])
  mul_mem' := by intros x y hx hy; exact (D.leibniz x y).trans (by rw [hx,hy]; simp)

variable {E : Derivation ℤ R R} {t : R}

section
variable {n : ℕ}

private noncomputable def expand (t : R) (c : Fin n → constants E) : R :=
  ∑ i, (c i : R) * t ^ i.val

private lemma expand_succ (c : Fin (n+1) → constants E) :
    expand t c = c 0 + ∑ i : Fin n, (c i.succ : R) * t ^ (i.val+1) := by
  rw [expand, Fin.sum_univ_succ]; simp

private lemma expand_der (ht : E t = 1) (c : Fin (n+1) → constants E) :
    E (expand t c) = expand t (fun i : Fin n => c i.succ * (i.succ.val : constants E)) := by
  have hc (i) : E (c i) = 0 := (c i).property
  rw [expand_succ, map_add, hc, zero_add, map_sum, expand]
  simp [hc, ht, mul_assoc]

end

variable {p : ℕ} [hp' : Fact p.Prime]

private lemma expand_ind (hp : (p : R) = 0) (ht : E t = 1) {n : ℕ} (hn : n ≤ p) :
    Injective (expand (E := E) (n := n) t) ∧
    ∀ x, E^[n] x = 0 → ∃ c : Fin n → constants E, expand t c = x := by
  induction n with
  | zero =>
    exact ⟨injective_of_subsingleton _, fun x h => ⟨0, by simp [expand]; exact h.symm⟩⟩
  | succ n ih =>
    have unit (i : Fin n) : IsUnit (i.succ.val : constants E) := by
      have c : (p : constants E) = 0 := Subtype.ext (by simpa using hp)
      refine IsUnit.natCast_of_isNilpotent_of_coprime (p := p) (by rw [c]; exact IsNilpotent.zero)
        (hp'.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ?_ ?_)) <;>
        simp only [Fin.val_succ] <;> omega
    obtain ⟨inj,exist⟩ := ih (by omega)
    constructor
    · intro x y h
      have e := congrArg E h
      rw [expand_der ht, expand_der ht] at e
      have a (i : Fin n) : x i.succ = y i.succ := (unit i).mul_left_inj.mp (congrFun (inj e) i)
      rw [expand_succ, expand_succ] at h
      simp only [a, add_left_inj] at h
      exact funext (Fin.cases (Subtype.ext h) a)
    · intro x hx
      rw [iterate_succ_apply] at hx
      obtain ⟨c, hc⟩ := exist _ hx
      have div (i : Fin n) : ∃ d, d * (i.succ.val : constants E) = c i := by
        exact ⟨c i * ↑((unit i).unit⁻¹), Units.inv_mul_cancel_right _ _⟩
      choose d hd using div
      let y := expand t (Fin.cons 0 d)
      have ey : E y = E x := by
        unfold y; rw [expand_der ht]; simp only [Fin.cons_succ, hd]; exact hc
      refine ⟨Fin.cons ⟨x-y, (map_sub E x y).trans (by rw [ey, sub_self])⟩ d, ?_⟩
      simp [y, expand_succ]

lemma euler_basis (hp : (p : R) = 0)
    (D : Derivation ℤ R R) (unit : IsUnit t) (ht : D t = t) (iter : ∀ x, D^[p] x = D x) :
    RingBasis (constants D).subtype (fun i : Fin p => t ^ i.val) := by
  let a := (unit.unit⁻¹ : Rˣ)
  let E := (a : R) • D
  have eq : constants D = constants E := by
    ext x
    exact a.isUnit.mul_right_eq_zero.symm
  rw [eq]
  have et : E t = 1 := by
    change (a:R) * D t = 1
    rw [ht]
    exact Units.inv_mul _
  have ep (x) : E^[p] x = ((a:R)^p + E^[p-1] a) * D x := by
    rw [add_mul, ← iter x]
    exact (E.iterate_prime_scale hp (.id _) D (a := a) (fun _ => rfl) x).trans (by
      rw [iter x]; rfl)
  have etp : E^[p] t = 0 := by
    have two := hp'.out.two_le
    rw [show p = p-2+1+1 by omega, iterate_succ_apply, iterate_succ_apply,
        et, E.map_one_eq_zero, iterate_map_zero]
  rw [ep, ht, unit.mul_left_eq_zero] at etp
  obtain ⟨inj,surj⟩ := expand_ind hp et le_rfl
  exact ⟨inj, fun x => surj x (by rw [ep, etp, zero_mul])⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
