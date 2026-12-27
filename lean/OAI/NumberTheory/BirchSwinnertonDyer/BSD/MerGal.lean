module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Mer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kappa

/-!
# Galois action on Mer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

lemma Common.Hodge.AInf.associated_smul_d {p : Nat.Primes} (g : Gp p) (j : ℤ) :
    Associated (g • d p j) (d p j) := by
  exact Common.Hodge.AInf.smul_d_associated p g j

namespace P4.Disk

open BSD.Common.Hodge

lemma d_reduction_ne_zero (p : Nat.Primes) (j : ℤ) :
    AInf.red (AInf.d p j) ≠ 0 := by
  rw [AInf.d, map_sub, AInf.red_phi_zpow, AInf.u, AInf.red_teich, map_one]
  apply sub_ne_zero.mpr
  rw [Ne, map_eq_one_iff _ (TiltInt.phi ^ (j-1)).injective]
  intro h
  apply (zeta_primitive p 1).ne_one (by simpa using p.2.one_lt)
  apply (algebraMap _ (Cp p)).injective
  rw [← epsilon_coord, h, map_one]
  simp

lemma merDenoms_le (p : Nat.Primes) :
    merDenoms p ≤ nonZeroDivisors (AInf p) := by
  rintro x ⟨j,n,hd⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  apply ne_zero_of_dvd_ne_zero _ hd
  apply pow_ne_zero
  exact ne_zero_of_map (d_reduction_ne_zero p j)

namespace Mer

lemma of_injective (p : Nat.Primes) : Function.Injective (of p) :=
  IsLocalization.injective _ (merDenoms_le p)

instance (p : Nat.Primes) : IsDomain (Mer p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (merDenoms_le p)

variable {p : Nat.Primes}

/-- Galois action. -/
def gal (g : Gp p) : Mer p →+* Mer p :=
  lift ((of p).comp (MulSemiringAction.toRingHom _ _ g)) fun j =>
    ((AInf.associated_smul_d g j).map (of p)).isUnit_iff.mpr (isUnit_d ..)

lemma gal_of (g : Gp p) (a : AInf p) :
    gal g (of p a) = of p (g • a) := lift_of _ _ _

lemma gal_one : gal (1 : Gp p) = RingHom.id _ :=
  ringHom_ext fun _ => by rw [gal_of, one_smul]; rfl

lemma gal_mul (g h : Gp p) : gal (g*h) = (gal g).comp (gal h) :=
  ringHom_ext fun _ => by rw [RingHom.comp_apply, gal_of, gal_of, gal_of, mul_smul]

lemma phi_comp_gal (g : Gp p) (i : ℤ) :
    (phi p i).comp (gal g) = (gal g).comp (phi p i) :=
  ringHom_ext fun _ => by
    rw [RingHom.comp_apply, RingHom.comp_apply, gal_of, phi_of, phi_of, gal_of,
      AInf.phi_zpow_smul]

end Mer
end P4.Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
