module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Flag

/-!
# Changing a theta representative
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common CategoryTheory
open Filter hiding principal

open Sch Cartier EC.Capstan
open scoped LocalNorm

attribute [local instance] integral_curve proper_curve smooth_dim_curve

variable {E : EC ℚ} {q : Nat.Primes} {C : E.Capstan q}

variable (C)

lemma veil_step (u : Pool q) : veil C.q u = (1-u) * veil C.q (C.q * u) := by
  have h : HasProd (fun n : ℕ => 1 - C.q^(n+1) * u) (veil C.q (C.q * u)) := by
    simpa only [pow_succ,mul_assoc] using hasProd C.small (C.q * u)
  simpa using (hasProd C.small u).unique (HasProd.zero_mul h)

lemma fan_step {u : Pool q} (hu : u ≠ 0) :
    fan C.q (C.q * u) = -u⁻¹ * fan C.q u := by
  unfold fan
  rw [show C.q * (C.q * u)⁻¹ = u⁻¹ by field_simp [C.q_ne], veil_step C u⁻¹,veil_step C u,
    ← mul_assoc _ ((1-u) * _), ← mul_assoc _ (1-u),
    show -u⁻¹ * (1-u) = 1-u⁻¹ by field_simp;ring]
  ring

/-- For two lifts of one point, fans with argument divided by those lifts
differ by a monomial. -/
lemma fan_move {a b : Pool q} (ha : a ≠ 0) (hb : b ≠ 0) (e : C.t a = C.t b) :
    ∃ (n : ℤ) (c : Pool q), c ≠ 0 ∧
      ∀ u ≠ 0, fan C.q (u/a) = c * u^n * fan C.q (u/b) := by
  obtain ⟨d,hd⟩ := (C.div_iff ha hb).mp e
  obtain rfl := (div_eq_iff hb).mp hd
  clear hd ha e
  have nz (d : ℤ) := mul_ne_zero (zpow_ne_zero d C.q_ne) hb
  induction d using Int.induction_on with
  | zero => exact ⟨0,1,one_ne_zero, by simp⟩

  | succ m ih =>
    obtain ⟨n,c,hc,k⟩ := ih
    let d : ℤ := m+1
    let a := C.q^d*b
    refine ⟨n+1,-c/a, div_ne_zero (neg_ne_zero.mpr hc) (nz _), fun u hu => ?_⟩
    change fan C.q (u/a) = _
    have r := fan_step C (div_ne_zero hu (nz d))
    have s : C.q * (u / a) = u / (C.q^(m:ℤ) * b) := by
      unfold a d
      rw [zpow_add₀ C.q_ne,zpow_one]
      field_simp [C.q_ne]
    rw [s,k _ hu] at r
    calc
      _ = -(u/a) * (-(u/a)⁻¹ * fan C.q (u/a)) := by
        rw [← mul_assoc,neg_mul_neg,mul_inv_cancel₀ (div_ne_zero hu (nz d)),one_mul]
      _ = _ := by rw [← r, zpow_add₀ hu,zpow_one]; ring
  | pred m ih =>
    obtain ⟨n,c,hc,k⟩ := ih
    let a := C.q ^ (-(m:ℤ)) * b
    refine ⟨n-1, -a*c,mul_ne_zero (neg_ne_zero.mpr (nz _)) hc, fun u hu => ?_⟩
    have s : u / (C.q ^ (-(m:ℤ)-1) * b) = C.q * (u / a) := by
      rw [zpow_sub₀ C.q_ne,zpow_one]
      unfold a
      field_simp
    rw [s,fan_step C (div_ne_zero hu (nz _)), k _ hu, zpow_sub₀ hu,zpow_one, inv_div]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
