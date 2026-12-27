module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.TensorPrimary
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Roots of unity at geometric points

`Ω.exp c : PMod p → Ω c` gives a compatible system (for p invertible).
Some utilities for the p-adic unit action on `PMod p`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Function Modular.Auto

variable {p : Nat.Primes} {n : ℕ}

section Units

variable {t : PMod p}

theorem Killed.smul {R M : Type*} [AddCommGroup M] [DistribSMul R M] {x : M}
    (hx : Killed p n x) (r : R) : Killed p n (r • x) :=
  hx.map (DistribSMul.toAddMonoidHom M r)

theorem Killed.smul_eq {r s : ℤ_[p]} (ht : Killed p n t)
    (h : r • (PMod.gen n : PMod p) = s • PMod.gen n) :
    r • t = s • t := by
  obtain ⟨k, rfl⟩ := ht.multiple
  rw [smul_comm, h, smul_comm]

theorem Killed.smul_eq_nsmul {r : ℤ_[p]} {a : ℕ} (ht : Killed p n t)
    (h : r • (PMod.gen n : PMod p) = a • PMod.gen n) :
    r • t = a • t :=
  (ht.smul_eq (h.trans (Nat.cast_smul_eq_nsmul ℤ_[p] a _).symm)).trans
    (Nat.cast_smul_eq_nsmul ..)

theorem Killed.zpow_smul_eq {r s : ℤ_[p]ˣ} (ht : Killed p n t)
    (h : r • (PMod.gen n : PMod p) = s • PMod.gen n) (k : ℤ) :
    r^k • t = s^k • t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one, mul_smul, mul_smul, ih]
    exact (ht.smul _).smul_eq h
  | pred k ih =>
    apply smul_left_cancel r
    rw [show r • (s^(-(k:ℤ)-1) • t) = s • (s^(-(k:ℤ)-1) • t) from
      (ht.smul _).smul_eq h]
    simpa only [sub_eq_add_neg, add_comm (-(k:ℤ)) (-1), zpow_add, zpow_neg, zpow_one,
      mul_smul, smul_inv_smul] using ih

@[simp] theorem order_unit_smul (r : ℤ_[p]ˣ) (t : PMod p) : addOrderOf (r • t) = addOrderOf t :=
  addOrderOf_injective (DistribSMul.toAddMonoidHom _ r)
    (fun _ _ => smul_left_cancel r) t

theorem exists_unit_smul_gen (h : addOrderOf t = p.val ^ n) :
    ∃ r : ℤ_[p]ˣ, r • PMod.gen n = t := by
  cases n with
  | zero =>
    simp at h
    exact ⟨1, by simp [h]⟩
  | succ n =>
    obtain ⟨r, rfl⟩ := (PMod.killed_iff _ _).mp
      (killed_iff_dvd.mpr (dvd_of_eq h))
    by_cases hr : IsUnit r
    · exact ⟨hr.unit, rfl⟩
    rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at hr
    obtain ⟨b, rfl⟩ := hr
    rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, PMod.gen_succ] at h
    have := killed_iff_dvd.mp (killed_gen (p := p) (n := n) |>.smul b)
    rw [h] at this
    exact False.elim <| (pow_lt_pow_right₀ p.prop.one_lt (Nat.lt_succ_self n)).not_ge
      (Nat.le_of_dvd (pow_pos p.prop.pos _) this)

end Units

namespace Ω

variable {c : Color}

theorem prime_nonzero (v : c.val ≠ p.val) : (p.val : Ω c) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (Ω c) c.val]
  rcases c.prop with hc|hc
  · exact fun h => v ((Nat.prime_dvd_prime_iff_eq hc p.prop).mp h)
  · simpa [hc] using p.prop.ne_zero

private theorem div : Divisible (Additive (Ω c)ˣ) := by
  intro n hn x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : Ω c) (Nat.pos_of_ne_zero hn)
  have hz' : z ≠ 0 := by intro e; rw [e, zero_pow hn] at hz; exact x.toMul.ne_zero hz.symm
  refine ⟨Additive.ofMul (Units.mk0 z hz'), Additive.toMul.injective (Units.ext ?_)⟩
  simpa

private theorem existsExp (p : Nat.Primes) (c : Color) :
    ∃ f : PMod p →+ Additive (Ω c)ˣ, c.val ≠ p.val → Injective f := by
  by_cases v : c.val ≠ p.val
  · have : NeZero (p.val : Ω c) := ⟨prime_nonzero v⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ω c) p.val
    let t : Additive (Ω c)ˣ := Additive.ofMul (hz.isUnit p.prop.ne_zero).unit
    have ht : Killed p 1 t := Additive.toMul.injective (Units.ext (by simp [t, hz.pow_eq_one]))
    obtain ⟨f, hf⟩ := PMod.send_gen div t 1 ht
    refine ⟨f, fun _ => (injective_iff_map_eq_zero f).mpr (fun x hx => ?_)⟩
    obtain ⟨n, hn⟩ := primary_pmod x
    induction n generalizing x with
    | zero => exact killed_zero_iff.mp hn
    | succ n ih =>
      have h : Killed p 1 x := ih _ (by rw [map_nsmul, hx, smul_zero]) (killed_shift.mpr hn)
      obtain ⟨a, rfl⟩ := h.multiple
      rw [map_nsmul, hf] at hx
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, PMod.addOrderOf_gen, pow_one]
      exact hz.dvd_of_pow_eq_one _ (by
        simpa [t] using congrArg (fun y : Additive (Ω c)ˣ => (y.toMul : Ω c)) hx)
  · exact ⟨0, fun w => (v w).elim⟩

/-- Compatible roots of unity. -/
def expHom (p : Nat.Primes) (c : Color) : PMod p →+ Additive (Ω c)ˣ :=
  (existsExp p c).choose

/-- Exponential into Ω. Injective if c ≠ p. -/
def exp (c : Color) (t : PMod p) : Ω c := (expHom p c t).toMul

theorem expHom_coe (t : PMod p) : ((expHom p c t).toMul : Ω c) = exp c t := by rfl

theorem exp_injective (v : c.val ≠ p.val) : Injective (exp (p := p) c) :=
  fun _ _ h => (existsExp p c).choose_spec v (Additive.toMul.injective (Units.ext h))

variable (c)

@[simp] theorem exp_ne_zero (t : PMod p) : exp c t ≠ 0 := Units.ne_zero _

@[simp] theorem exp_zero : exp c (0 : PMod p) = 1 := by simp [exp]

theorem exp_add (t u : PMod p) : exp c (t+u) = exp c t * exp c u := by simp [exp]

@[simp] theorem exp_neg (t : PMod p) : exp c (-t) = (exp c t)⁻¹ := by simp [exp]

theorem exp_nsmul (n : ℕ) (t : PMod p) : exp c (n • t) = exp c t ^ n := by simp [exp]

theorem exp_pow {t : PMod p} (ht : Killed p n t) : exp c t ^ (p.val ^ n) = 1 := by
  rw [← exp_nsmul, ht.eq, exp_zero]

variable {c}

theorem order_exp (v : c.val ≠ p.val) (t : PMod p) : orderOf (exp c t) = addOrderOf t := by
  refine IsPrimitiveRoot.iff_orderOf.mp ⟨?_, ?_⟩
  · rw [← exp_nsmul, addOrderOf_nsmul_eq_zero, exp_zero]
  · intro l h
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    exact exp_injective v (by rw [exp_nsmul, h, exp_zero])

theorem primitive (v : c.val ≠ p.val) (n : ℕ) :
    IsPrimitiveRoot (exp c (PMod.gen n : PMod p)) (p.val ^ n) := by
  rw [IsPrimitiveRoot.iff_orderOf, order_exp v, PMod.addOrderOf_gen]

theorem exists_exp (v : c.val ≠ p.val) {z : Ω c} (h : z ^ (p.val ^ n) = 1) :
    ∃ t : PMod p, Killed p n t ∧ exp c t = z := by
  obtain ⟨i, _, e⟩ := (primitive v n).eq_pow_of_pow_eq_one h
  exact ⟨i • (PMod.gen n : PMod p), killed_gen.nsmul _, by rw [exp_nsmul, e]⟩

theorem exists_exp_unit (v : c.val ≠ p.val) {z : Ω c} (h : IsPrimitiveRoot z (p.val ^ n)) :
    ∃ r : ℤ_[p]ˣ, exp c (r • (PMod.gen n : PMod p)) = z := by
  obtain ⟨t, _, rfl⟩ := exists_exp v h.pow_eq_one
  rw [IsPrimitiveRoot.iff_orderOf, order_exp v] at h
  obtain ⟨r, rfl⟩ := Moon.exists_unit_smul_gen h
  exact ⟨r, rfl⟩

end Ω
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
