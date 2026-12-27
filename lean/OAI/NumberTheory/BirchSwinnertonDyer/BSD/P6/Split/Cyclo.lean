module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler

/-!
The input cyclotomic representation for patching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

open Nat (Primes)
open Common Patch

def rep (p : Primes) (d : Bool) : RepMat Γ Unit ℤ_[p] :=
  (Matrix.scalar Unit).toMonoidHom.comp (κ p * ((Int.castRingHom _).toMonoidHom.comp (χ d)))

theorem rep_entry (p d g) (i j : Unit) :
    rep p d g i j = κ p g * χ d g := rfl

theorem dual_entry (p d g) (i j : Unit) :
    arithDual (rep p d) g i j = χ d g := by
  change κ p g * (κ p g⁻¹ * χ d (g⁻¹)) = χ d g
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, χ_inv]

theorem wheel_rep (p : Primes) (d : Bool) (q : Primes)
    {A : Type*} [CommRing A] (i : ℤ_[p] →+* A) (ζ : Γ →* A) :
    wheel (rep p d) q i ζ = 1 - ζ (ratPlace q).arithFrob * χ d (ratPlace q).arithFrob := by
  rw [wheel,Matrix.det_unique]
  simp [pushM_apply,dual_entry,χ_inv]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
