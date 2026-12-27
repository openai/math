module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.XiProd

/-!
# Inverting cyclotomic denominators
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk

open BSD.Common.Hodge

variable (p : Nat.Primes)

/-- Multiplicative system for inverting all `d p j`. -/
@[expose] def merDenoms : Submonoid (AInf p) where
  carrier := {x | ∃ j : ℤ, ∃ n : ℕ, x ∣ AInf.d p j ^ n}
  one_mem' := ⟨0,0,one_dvd _⟩
  mul_mem' := by
    rintro x y ⟨i,m,hx⟩ ⟨j,n,hy⟩
    refine ⟨max i j, m+n, ?_⟩
    rw [pow_add]
    exact mul_dvd_mul
      (hx.trans (pow_dvd_pow_of_dvd (AInf.d_dvd_d p (le_max_left ..)) _))
      (hy.trans (pow_dvd_pow_of_dvd (AInf.d_dvd_d p (le_max_right ..)) _))

-- Seal the choice of localization: crucial to avoid kernel replay
-- blowups from unfolding Witt vectors through the localization.
private structure Model where
  R : Type
  [ring : CommRing R]
  [alg : Algebra (AInf p) R]
  loc : IsLocalization (merDenoms p) R

private opaque model : Model p := ⟨Localization (merDenoms p), inferInstance⟩

/-- Meromorphic coefficient ring, with all `d p j` inverted. -/
def Mer : Type := (model p).R

namespace Mer

@[no_expose] instance : CommRing (Mer p) := (model p).ring

@[no_expose] instance : Algebra (AInf p) (Mer p) := (model p).alg

instance : IsLocalization (merDenoms p) (Mer p) := (model p).loc

@[expose] section

/-- Structure map from `AInf`. -/
abbrev of : AInf p →+* Mer p := algebraMap _ _

instance : Algebra ℤ_[p] (Mer p) := ((of p).comp (algebraMap _ _)).toAlgebra

instance : IsScalarTower ℤ_[p] (AInf p) (Mer p) :=
  IsScalarTower.of_algebraMap_eq' rfl

lemma isUnit_d (j : ℤ) : IsUnit (of p (AInf.d p j)) :=
  IsLocalization.map_units _ (⟨AInf.d p j, j, 1, by rw [pow_one]⟩ : merDenoms p)

variable {p}

lemma clear (x : Mer p) : ∃ (j : ℤ) (n : ℕ) (a : AInf p),
    of p (AInf.d p j) ^ n * x = of p a := by
  obtain ⟨⟨b,s⟩, h⟩ := IsLocalization.surj (merDenoms p) x
  change x * of p s = of p b at h
  obtain ⟨j,n,t,ht⟩ := s.property
  exact ⟨j,n,b*t, by rw [← map_pow, ht, map_mul, mul_comm _ x, ← mul_assoc, h, map_mul]⟩

lemma isUnit_xi (p : Nat.Primes) (j : ℤ) : IsUnit (of p (AInf.xi p j)) :=
  isUnit_of_dvd_unit (map_dvd _ (AInf.xi_dvd_d_of_lt p (lt_add_one j))) (isUnit_d _ _)

variable (p)

/-- d as unit. -/
def dUnit (j : ℤ) : (Mer p)ˣ := (isUnit_d p j).unit

lemma val_dUnit (j : ℤ) : (dUnit p j : Mer p) = of p (AInf.d p j) := rfl

lemma isUnit_xiProd (i j : ℤ) : IsUnit (of p (AInf.xiProd p i j)) := by
  rw [AInf.xiProd, map_prod]
  exact IsUnit.prod_iff.mpr fun _ _ => isUnit_xi ..

/-- Product of intervening legs, as a unit. -/
def xiProdUnit (i j : ℤ) : (Mer p)ˣ := (isUnit_xiProd p i j).unit

lemma val_xiProdUnit (i j : ℤ) :
    (xiProdUnit p i j : Mer p) = of p (AInf.xiProd p i j) := rfl

lemma dUnit_mul_xiProdUnit {i j : ℤ} (h : i ≤ j) :
    dUnit p i * xiProdUnit p i j = dUnit p j := by
  apply Units.ext
  rw [Units.val_mul, val_dUnit, val_xiProdUnit, val_dUnit, ← map_mul, AInf.d_mul_xiProd p h]

variable {p}

section Lift

variable {S : Type*} [CommRing S]

lemma ringHom_ext {f g : Mer p →+* S}
    (h : ∀ x, f (of p x) = g (of p x)) : f = g :=
  IsLocalization.ringHom_ext (merDenoms p) (RingHom.ext h)

variable (f : AInf p →+* S) (hf : ∀ j, IsUnit (f (AInf.d p j)))

/-- Extend a map that inverts all `d`. -/
def lift (hf : ∀ j, IsUnit (f (AInf.d p j))) : Mer p →+* S :=
  IsLocalization.lift (M := merDenoms p) (g := f) (by
    intro x
    obtain ⟨j,n,hx⟩ := x.property
    exact isUnit_of_dvd_unit (map_dvd f hx) (by rw [map_pow]; exact (hf j).pow n))

lemma lift_of (x : AInf p) : lift f hf (of p x) = f x :=
  IsLocalization.lift_eq _ x

end Lift

variable (p)

/-- Frobenius powers. -/
def phi (i : ℤ) : Mer p →+* Mer p :=
  lift ((of p).comp (AInf.phi ^ i).toRingHom) (fun j => by
    change IsUnit (of p ((AInf.phi ^ i) _))
    rw [AInf.phi_zpow_d]
    exact isUnit_d ..)

lemma phi_of (i : ℤ) (x : AInf p) :
    phi p i (of p x) = of p ((AInf.phi ^ i) x) :=
  lift_of _ _ x

lemma phi_zero : phi p 0 = RingHom.id _ :=
  ringHom_ext fun _ => by rw [phi_of, zpow_zero]; rfl

lemma phi_add (i j : ℤ) : phi p (i+j) = (phi p i).comp (phi p j) :=
  ringHom_ext fun _ => by rw [RingHom.comp_apply, phi_of, phi_of, phi_of, zpow_add]; rfl

lemma phi_neg_phi (i : ℤ) (x : Mer p) : phi p (-i) (phi p i x) = x := by
  rw [← RingHom.comp_apply, ← phi_add, neg_add_cancel, phi_zero]; rfl

end
end Mer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
