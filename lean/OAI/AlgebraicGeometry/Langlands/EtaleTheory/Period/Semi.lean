module

public import Mathlib.RingTheory.Perfection

/-!
# A primitive element in perfection of valuation ring mod p
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open Perfection

variable {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] [CharP B p]

set_option backward.isDefEq.respectTransparency.types false in
/-- A perfectoid uniformizer tower generates the kernel of projection
from perfection to a semiperfect valuation quotient. -/
lemma principal (x : Perfection B p)
    (h : ∀ n y, y ^ p ^ n = 0 → coeff B p n x ∣ y)
    (k : ∀ n a b, coeff B p (n+1) x * a = coeff B p (n+1) x * b → a ^ p = b ^ p)
    (y : Perfection B p) (hy : coeff B p 0 y = 0) : x ∣ y := by
  choose z hz using fun n => h n (coeff B p n y) (Eq.trans (coeffMonoidHom_pow_p_pow_self y n) hy)
  refine ⟨⟨fun n => z (n+1)^p, ?_⟩, ?_⟩
  · intro n
    apply k n
    rw [← hz, ← coeff_pow_p' y, ← coeff_pow_p' x (n+1), ← mul_pow, ← hz]
  · apply Perfection.ext
    intro n
    rw [map_mul, coeff_mk, ← coeff_pow_p', ← coeff_pow_p' x n, ← mul_pow, ← hz]

public lemma perfectDomain [Nontrivial B] (h : ∀ a b : B, a ∣ b ∨ b ∣ a) :
    IsDomain (Perfection B p) := by
  have test (a b : B) (ha : a ^ p ≠ 0) (hb : b ^ p ≠ 0) : a * b ≠ 0 := by
    have step (a b : B) (ha : a ^ p ≠ 0) (d : b ∣ a) : a * b ≠ 0 := by
      intro e
      have z : a*b ∣ a^p :=
        (show a*b ∣ a^2 by rw [sq]; exact mul_dvd_mul_left _ d).trans
          (pow_dvd_pow _ (Fact.out : p.Prime).two_le)
      rw [e, zero_dvd_iff] at z
      exact ha z
    rcases h b a with d|d
    · exact step _ _ ha d
    · rw [mul_comm]
      exact step _ _ hb d
  have nz (x : Perfection B p) (hx : x ≠ 0) : ∃ n, coeff B p n x ≠ 0 := by
    by_contra! z
    exact hx (Perfection.ext fun n => by rw [z, map_zero])
  have : NoZeroDivisors (Perfection B p) := ⟨by
    intro x y hxy
    by_contra! z
    obtain ⟨m, hm⟩ := nz x z.1
    obtain ⟨n, hn⟩ := nz y z.2
    have t := congrArg (coeff B p (max m n + 1)) hxy
    rw [map_zero, map_mul] at t
    exact test _ _ (by rw [coeff_pow_p']; exact coeff_ne_zero_of_le hm (le_max_left ..))
      (by rw [coeff_pow_p']; exact coeff_ne_zero_of_le hn (le_max_right ..)) t⟩
  have := (coeff B p 0).domain_nontrivial
  exact NoZeroDivisors.to_isDomain _

variable {V : Type} [CommRing V] [IsDomain V]

/-- With lifts of coefficients to exact roots of p, kernel is principal.
Works for every rank. -/
public lemma principal_val (hv : ∀ a b : V, a ∣ b ∨ b ∣ a)
    (hp : (p : V) ≠ 0) (π : V →+* B) (hs : Function.Surjective π)
    (hk : ∀ a, π a = 0 → (p : V) ∣ a)
    (x : Perfection B p) (hx : ∀ n, ∃ a, π a = coeff B p n x ∧ a ^ p ^ n = p) :
    ∀ y : Perfection B p, coeff B p 0 y = 0 → x ∣ y := by
  refine principal x ?_ ?_
  · intro n y hy
    obtain ⟨a, ha, ea⟩ := hx n
    obtain ⟨b, rfl⟩ := hs y
    rw [← map_pow] at hy
    have d := hk _ hy
    rw [← ha]
    refine map_dvd π ?_
    rcases hv a b with d|⟨c,rfl⟩
    · exact d
    · have hn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
      rw [mul_pow] at ea
      obtain ⟨u, hu⟩ := d
      have e : u*c^(p^n) = 1 := mul_left_cancel₀ hp (by rw [← mul_assoc, ← hu, ea, mul_one])
      have cd : c ∣ (1 : V) := by
        rw [← e]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ hn.ne') _
      simpa using mul_dvd_mul_left b cd
  · intro n y z e
    obtain ⟨a, ha, ea⟩ := hx (n+1)
    obtain ⟨b, hb⟩ := hs (y-z)
    have d := hk (a*b) (by rw [map_mul, ha, hb, mul_sub, e, sub_self])
    rw [← sub_eq_zero, ← sub_pow_char, ← hb, ← map_pow]
    obtain ⟨m, em⟩ : ∃ m, p^(n+1) = (m+1)+1 := by
      have := Nat.lt_pow_self (n := n+1) (Fact.out : p.Prime).one_lt
      exact ⟨_, (Nat.sub_add_cancel (by omega : 2 ≤ p ^ (n+1))).symm⟩
    rw [em, pow_succ'] at ea
    have ha₀ : a ≠ 0 := by
      intro h
      exact hp (by rw [← ea, h, zero_mul])
    rw [← ea, mul_dvd_mul_iff_left ha₀] at d
    have d₁ : (p : V) ∣ b^p := by
      rw [← ea, ← pow_succ']
      exact (pow_dvd_pow _ (by have := (Fact.out : p.Prime).two_le; nlinarith :
        (m+1)+1 ≤ (m+1)*p)).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd d _)
    simpa [CharP.cast_eq_zero B p] using map_dvd π d₁

public lemma primitive_ne [Nontrivial B]
    (hp : (p : V) ≠ 0) (π : V →+* B)
    (hk : ∀ a, π a = 0 → (p : V) ∣ a)
    (x : Perfection B p) (hx : ∀ n, ∃ a, π a = coeff B p n x ∧ a ^ p ^ n = p) :
    x ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha, ea⟩ := hx 1
  rw [pow_one] at ea
  have d := pow_dvd_pow_of_dvd (hk a (by rw [ha, map_zero])) p
  rw [ea] at d
  have d₂ := (pow_dvd_pow _ (Fact.out : p.Prime).two_le).trans d
  have d₁ : (p : V) ∣ (1 : V) :=
    (mul_dvd_mul_iff_left hp).mp (by simpa [sq] using d₂)
  simpa [CharP.cast_eq_zero B p] using map_dvd π d₁

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
