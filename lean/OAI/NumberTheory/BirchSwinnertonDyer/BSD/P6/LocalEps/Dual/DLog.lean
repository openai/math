module
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Residue substitution calculation

Abstract dlog identities for annulus-like algebras.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual
open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A]
  (D : Derivation K A A)

omit [CharZero K] in
def dl (u : Aˣ) : A := D u * u⁻¹.val

omit [CharZero K] in
theorem dl_mul (u v : Aˣ) : dl D (u*v) = dl D u + dl D v := by
  simp only [dl, Units.val_mul, mul_inv_rev, D.leibniz, smul_eq_mul]
  linear_combination D u * u⁻¹.val * v.val_inv + D v * v⁻¹.val * u.val_inv

omit [CharZero K] in
theorem dl_zpow (u : Aˣ) (n : ℤ) : dl D (u^n) = n • dl D u := by
  let f : Additive Aˣ →+ A :=
    AddMonoidHom.mk' (fun v => dl D v.toMul) (fun _ _ => dl_mul D _ _)
  exact map_zsmul f n (Additive.ofMul u)

omit [CharZero K] in
theorem dl_pow (u : Aˣ) (n : ℕ) : dl D (u^n) = n • dl D u := by
  simpa only [zpow_natCast, natCast_zsmul] using dl_zpow D u n

omit [CharZero K] in
theorem dl_mul_val (u : Aˣ) : dl D u * u = D u := by
  rw [dl, mul_assoc, Units.inv_mul, mul_one]

variable (ct : A →L[K] K) (h : ∀ a, ct (D a) = 0)
include h

/-- Residue of `u^i du` vanishes away from `i = -1`. -/
theorem ct_dl (u : Aˣ) (i : ℤ) :
    ct ((u^i).val * D u) = if i = -1 then ct (dl D u) else 0 := by
  have e : (u^i).val * D u = dl D u * (u^(i+1)).val := by
    rw [← dl_mul_val, zpow_add, zpow_one, Units.val_mul]; ring
  rw [e]
  split
  · subst i
    simp
  · have a := h (u^(i+1)).val
    rw [← dl_mul_val, dl_zpow, smul_mul_assoc, map_zsmul] at a
    exact (smul_eq_zero.mp a).resolve_left (by omega)

/-- A unit strictly near a constant, up to scaling, has zero winding. -/
theorem ct_dl_zero (u : Aˣ) (c : K) (hu : ‖1 - c • u.val‖ < 1) :
    ct (dl D u) = 0 := by
  let w := 1 - c • u.val
  have e (n : ℕ) : ct (w^n * dl D u) = ct (dl D u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have diff : w^(n+1) * dl D u - w^n * dl D u = w^n * D w := by
        rw [pow_succ, mul_assoc, ← mul_sub]
        congr 1
        dsimp [w]
        rw [map_sub, D.map_one_eq_zero, show D (c • u.val) = _ from D.map_smul .., sub_mul, one_mul, smul_mul_assoc, mul_comm u.val,
          dl_mul_val]
        abel
      have a := h (w^(n+1))
      rw [D.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, map_nsmul, ← diff, map_sub, ih] at a
      exact sub_eq_zero.mp ((smul_eq_zero.mp a).resolve_left (by omega))
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu
  have cl : IsClosed {x | ct (x * dl D u) = ct (dl D u)} :=
    isClosed_eq (ct.continuous.comp (continuous_id.mul continuous_const)) continuous_const
  have z := cl.mem_of_tendsto t (Eventually.of_forall e)
  symm
  simpa using z

/-- Substitution in cyclotomic coordinates. `x` the fine X, `u` the coarse.
The left side is the residue for `dlog(1+X)`, times substitution exponent.
Closeness means that the coarse coordinate differs from a scalar times `x^d`
by strictly small relative error. -/
theorem substitution (x : Aˣ) (hx : D x = x) (hct : ct 1 = 1) (y : Aˣ) (hy : y.val = 1 + x.val)
    (u : Aˣ) (k d : ℕ) (hu : 1 + u.val = y.val ^ k)
    (c : K) (close : ‖1 - c • (u.val * (x^(-(d:ℤ))).val)‖ < 1) (i : ℤ) :
    k * ct ((u^i).val * (1 + u.val) * x.val * y⁻¹.val) = if i = -1 then (d:K) else 0 := by
  have dlog : ct (dl D u) = d := by
    have z := ct_dl_zero D ct h (u * x^(-(d:ℤ))) c close
    have dx : dl D x = 1 := by rw [dl, hx, Units.mul_inv]
    rw [dl_mul, dl_zpow, map_add, map_zsmul, dx, hct, zsmul_eq_mul, mul_one,
      Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] at z
    exact sub_eq_zero.mp z
  have du : D u = k • ((1+u.val) * x.val * y⁻¹.val) := by
    have t : D u = D (y^k).val := by rw [Units.val_pow_eq_pow_val, ← hu, map_add, D.map_one_eq_zero, zero_add]
    rw [t, ← dl_mul_val, dl_pow, dl, Units.val_pow_eq_pow_val, ← hu]
    rw [hy, map_add, D.map_one_eq_zero, zero_add, hx, smul_mul_assoc, mul_comm _ (1+u.val),
      mul_assoc]
  have z := ct_dl D ct h u i
  rwa [dlog, du, mul_smul_comm, map_nsmul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc] at z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual
