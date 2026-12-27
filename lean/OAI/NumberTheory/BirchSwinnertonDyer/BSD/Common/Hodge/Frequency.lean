module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Flat
public import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.AdicCompletion.Topology


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

namespace AInf

variable {p : Nat.Primes}

lemma padicMap_injective (p : Nat.Primes) :
    Function.Injective (padicMap (p := p)) := by
  unfold padicMap
  exact toWitt.symm.injective.comp
    ((WittVector.map_injective _ (RingHom.injective _)).comp (WittVector.equiv p).symm.injective)

instance : CharZero (AInf p) := charZero_of_injective_ringHom (padicMap_injective p)

instance : IsAdicComplete (Ideal.span {(p : AInf p)}) (AInf p) := by
  rw [← IsAdicComplete.congr_ringEquiv _ toWitt, Ideal.map_span, Set.image_singleton,
    map_natCast]
  infer_instance

lemma red_eq_zero (x : AInf p) : red x = 0 ↔ (p : AInf p) ∣ x := by
  constructor
  · intro h
    have hw : toWitt x ∈ RingHom.ker WittVector.constantCoeff := by
      rw [RingHom.mem_ker, constantCoeff_toWitt, h]
    rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hw
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using map_dvd toWitt.symm hw
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

lemma red_surjective (p : Nat.Primes) : Function.Surjective (red (p := p)) :=
  fun x => ⟨_, red_teich x⟩

instance : IsLocalHom (red (p := p)) := by
  constructor
  intro x h
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  have hx : x * teich y - 1 ∈ Ideal.span {(p : AInf p)} := by
    rw [Ideal.mem_span_singleton, ← red_eq_zero, map_sub, map_mul, red_teich, hy,
      map_one, sub_self]
  have hx' := Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot _ hx) 1
  rw [mul_one, sub_add_cancel] at hx'
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hx'
  exact IsUnit.of_mul_eq_one (teich y * z) (by rw [← mul_assoc, hz])

instance : IsLocalRing (AInf p) := red.domain_isLocalRing

end AInf

lemma int_induction {P : ℤ → Prop} (h : P 0) (hs : ∀ j : ℤ, P j ↔ P (j+1))
    (j : ℤ) : P j := by
  induction j using Int.induction_on with
  | zero => exact h
  | succ j ih => exact (hs _).mp ih
  | pred j ih => exact (hs _).mpr (by rwa [sub_add_cancel])

lemma ringAut_succ {R : Type*} [Add R] [Mul R] (φ : R ≃+* R) (j : ℤ) (x : R) :
    (φ^(j+1)) x = φ ((φ^j) x) := by
  rw [add_comm, zpow_add, zpow_one, RingAut.mul_apply]

lemma ringAut_intertwine {R S : Type*} [Add R] [Mul R] [Add S] [Mul S]
    (φ : R ≃+* R) (ψ : S ≃+* S) (f : R → S)
    (h : ∀ x, f (φ x) = ψ (f x)) (j : ℤ) (x : R) :
    f ((φ^j) x) = (ψ^j) (f x) := by
  induction j using int_induction with
  | h => simp only [zpow_zero, RingAut.one_apply]
  | hs j => rw [ringAut_succ, ringAut_succ, h, ψ.injective.eq_iff]

abbrev TiltInt.phi {p : Nat.Primes} : TiltInt p ≃+* TiltInt p :=
  frobeniusEquiv _ p

lemma TiltInt.phi_apply {p : Nat.Primes} (x : TiltInt p) :
    TiltInt.phi x = x ^ (p : ℕ) := rfl

namespace AInf

variable {p : Nat.Primes}

lemma red_phi (x : AInf p) : red (phi x) = TiltInt.phi (red x) := by
  rw [← constantCoeff_toWitt, ← constantCoeff_toWitt x,
    toWitt_phi, WittVector.frobeniusEquiv_apply, TiltInt.phi_apply]
  exact WittVector.coeff_frobenius_charP p _ 0

lemma phi_teich (x : TiltInt p) : phi (teich x) = teich (TiltInt.phi x) := by
  apply toWitt.injective
  rw [toWitt_phi, toWitt_teich, toWitt_teich, WittVector.frobeniusEquiv_apply,
    WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
  rfl

lemma phi_smul (g : Gp p) (x : AInf p) : phi (g • x) = g • phi x := by
  apply toWitt.injective
  rw [toWitt_phi, toWitt_smul, toWitt_smul, toWitt_phi, WittVector.frobeniusEquiv_apply]
  ext n
  rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff, WittVector.map_coeff,
    WittVector.coeff_frobenius_charP, map_pow]

lemma red_phi_zpow (j : ℤ) (x : AInf p) :
    red ((phi^j) x) = (TiltInt.phi^j) (red x) :=
  ringAut_intertwine phi TiltInt.phi red red_phi j x

lemma phi_zpow_teich (j : ℤ) (x : TiltInt p) :
    (phi^j) (teich x) = teich ((TiltInt.phi^j) x) :=
  (ringAut_intertwine TiltInt.phi phi teich (fun x => (phi_teich x).symm) j x).symm

lemma phi_zpow_smul (j : ℤ) (g : Gp p) (x : AInf p) :
    (phi^j) (g • x) = g • (phi^j) x :=
  (ringAut_intertwine phi phi (g • ·) (fun x => (phi_smul g x).symm) j x).symm

variable (p)

/-- [ε]. -/
def u : AInf p := teich (epsilon p)

/-- [p-flat]. -/
def z : AInf p := teich (pFlat p)

/-- Nonnegative rational powers of `z`. -/
def zPow (r : ℚ≥0) : AInf p := teich (pFlatPow p r)

/-- Denominator at frequency p^j. -/
def d (j : ℤ) : AInf p := (phi^(j-1)) (u p) - 1

/-- Leg at frequency p^j: `d p (j+1) / d p j`. -/
def xi (j : ℤ) : AInf p :=
  ∑ i ∈ Finset.range (p : ℕ), ((phi^(j-1)) (u p)) ^ i

lemma d_one : d p 1 = u p - 1 := by
  rw [d, sub_self, zpow_zero, RingAut.one_apply]

lemma phi_u : phi (u p) = u p ^ (p : ℕ) := by
  rw [u, phi_teich, TiltInt.phi_apply, map_pow]

lemma d_mul_xi (j : ℤ) : d p j * xi p j = d p (j+1) := by
  unfold d xi
  rw [mul_geom_sum, ← map_pow, ← phi_u]
  rw [show j+1-1 = (j-1)+1 by omega, zpow_add, zpow_one, RingAut.mul_apply]

lemma phi_zpow_d (i j : ℤ) : (phi^i) (d p j) = d p (j+i) := by
  unfold d
  rw [map_sub, map_one, show j+i-1 = i+(j-1) by omega, zpow_add, RingAut.mul_apply]

lemma phi_zpow_xi (i j : ℤ) : (phi^i) (xi p j) = xi p (j+i) := by
  unfold xi
  rw [map_sum, show j+i-1 = i+(j-1) by omega, zpow_add, RingAut.mul_apply]
  simp only [map_pow]

@[simp] lemma zPow_zero : zPow p 0 = 1 := by rw [zPow, pFlatPow_zero, map_one]

lemma zPow_add (r s : ℚ≥0) : zPow p (r+s) = zPow p r * zPow p s := by
  simp only [zPow, pFlatPow_add, map_mul]

lemma zPow_mul_natCast (r : ℚ≥0) (n : ℕ) : zPow p (r*n) = zPow p r ^ n := by
  simp only [zPow, pFlatPow_mul_natCast, map_pow]

lemma zPow_one : zPow p 1 = z p := rfl

@[simp] lemma red_zPow (r : ℚ≥0) : red (zPow p r) = pFlatPow p r :=
  red_teich _

@[simp] lemma red_z : red (z p) = pFlat p := red_teich _

lemma phi_zPow (r : ℚ≥0) : phi (zPow p r) = zPow p (r * (p : ℕ)) := by
  unfold zPow
  rw [phi_teich, TiltInt.phi_apply, pFlatPow_mul_natCast]

lemma phi_zpow_zPow (j : ℤ) (r : ℚ≥0) :
    (phi^j) (zPow p r) = zPow p (r * ((p : ℕ) : ℚ≥0)^j) := by
  have hp : ((p : ℕ) : ℚ≥0) ≠ 0 := by exact_mod_cast p.2.ne_zero
  induction j using int_induction with
  | h => rw [zpow_zero, RingAut.one_apply, zpow_zero, mul_one]
  | hs j =>
    rw [ringAut_succ, zpow_add₀ hp, zpow_one, ← mul_assoc, ← phi_zPow,
      phi.injective.eq_iff]

lemma phi_zpow_z (j : ℤ) : (phi^j) (z p) = zPow p (((p : ℕ) : ℚ≥0)^j) := by
  rw [← zPow_one, phi_zpow_zPow, one_mul]

end AInf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
