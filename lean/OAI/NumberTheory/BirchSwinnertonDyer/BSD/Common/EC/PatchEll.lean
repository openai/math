module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchImpl.EllImpl

/-!
# Elliptic input to patching

In the integral Betti frame, so no basis changes needed at the interfaces
with points or periods. We use `localPoly`: at q ≠ p the arithmetic
Euler polynomial (geometric Frobenius) over ℤp.

* Frame condition on any set S containing p and all q of degree <2.
* Vertical condition at almost all p.
* Commutator with complex conjugation has no eigenvalue 1 for some
  choice of second element; also mod p almost everywhere.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open BSD.P6.Patch
open Nat (Primes)
open Filter

variable (E : EC ℚ) {p q : Primes}

theorem cof_unram_iff (hq : q ≠ p) :
    (∀ g ∈ (ratPlace q).inertia, E.cof.act p g = 1) ↔ E.degree q = 2 := by
  exact PatchImpl.cof_unram_iff E hq

theorem cof_dual_unram (hq : q ≠ p) (hd : E.degree q = 2) :
    ∀ g ∈ (ratPlace q).inertia, arithDual (E.cof.act p) g = 1 := by
  exact PatchImpl.cof_dual_unram E hq hd

theorem patch_bright (hq : q ≠ p) :
    Bright (E.cof.act p) q (E.localPoly p q) := by
  exact PatchImpl.patch_bright E hq

theorem patch_frame {S : Finset Primes} (hp : p ∈ S)
    (h : ∀ q ∉ S, E.degree q = 2) (a : ℤ_[p]) :
    Frame S (E.cof.act p) (E.localPoly p) a := by
  exact PatchImpl.patch_frame E hp h a

theorem patch_vertical :
    ∀ᶠ p : Primes in cofinite, ∀ a : ℤ_[p], Vertical (E.cof.act p) a := by
  exact PatchImpl.patch_vertical E

theorem exists_comm_det (p : Primes) :
    ∃ h : GalAbs ℚ, (E.cof.act p (qbarConj * h * qbarConj⁻¹ * h⁻¹) - 1).det ≠ 0 := by
  exact PatchImpl.exists_comm_det E p

theorem exists_comm_unit :
    ∀ᶠ p : Primes in cofinite, ∃ h : GalAbs ℚ,
      IsUnit (E.cof.act p (qbarConj * h * qbarConj⁻¹ * h⁻¹) - 1).det := by
  exact PatchImpl.exists_comm_unit E

theorem patch_latch (p : Primes) : Latch (E.cof.act p) := by
  exact PatchImpl.patch_latch E p

theorem wheel_eq (hq : q ≠ p) (hd : E.degree q = 2)
    {R : Type*} [CommRing R] (i : ℤ_[p] →+* R) (χ : GalAbs ℚ →* R) :
    wheel (E.cof.act p) q i χ =
      (E.localPoly p q).eval₂ i (χ (ratPlace q).arithFrob) :=
  (E.patch_bright hq).dual.wheel (E.cof_dual_unram hq hd) i χ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
