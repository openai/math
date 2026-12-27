module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization

/-!
# Induced and theta polarizations
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory BSDSpec.Quintic.Theta
open P6.Three89 (F1 R)

attribute [local instance] field

open Biext AV

lemma induced : IsPolarization (Λ ≫ PA.linear) := by
  have := GS.closedImmersion_of_mono L.i
  rw [← i_minD, minD, Category.assoc, Preadditive.neg_comp, L.d_pa,
    ← Preadditive.neg_comp]
  exact (positive W PF_seal.polar).pull L.i inferInstance

lemma selfAdjoint : PA.IsAdjoint PA U U := by
  rw [U_eq]
  have h : PA.IsAdjoint PA s (s^4) := by simpa using L.pa_pow PF 1 4 rfl
  have k : PA.IsAdjoint PA (s^4) s := by simpa using L.pa_pow PF 4 1 rfl
  nth_rw 2 [add_comm]
  exact h.add k

lemma theta_pol : IsPolarization (ev theta ≫ PA.linear) := by
  have commute : Λ*U = U*Λ := by
    have h := congrArg ev (mul_comm (1-Polynomial.X) u)
    rwa [map_mul,map_mul,map_sub,map_one,ev_X] at h
  have comp : U ≫ (Λ ≫ PA.linear) ≫ dualHom U = (Λ*U^2) ≫ PA.linear := by
    have h := (isAdjoint_iff_linear ..).mp selfAdjoint
    rw [Category.assoc, ← h]
    rw [sq,←mul_assoc,commute,End.mul_def,End.mul_def]
    simp only [Category.assoc]
  have : IsIso (show A.toGS ⟶ A.toGS from U) := ⟨(1 + U : End A.toGS), U_inv, U_unit⟩
  have p := sum_pol (fun _ : Bool => U)
    (fun _ _ _ h => (cancel_mono U).mp (h false)) induced
  rw [Fintype.sum_bool,comp] at p
  rw [theta_eq,two_mul,add_mul]
  erw [Preadditive.add_comp]
  exact p

lemma polar_test (f : End A.toGS) :
    PA.spec.IsPolarization f.spec ↔ IsPolarization (f ≫ PA.linear) :=
  PA.spec_isPolarization_linear f PA.linear_isAdjoint

lemma polar : Polar b PA.spec where
  induced := (polar_test Λ).mpr induced
  degree_induced := deg_lam
  degrees g := by
    obtain ⟨f,rfl⟩ := GS.spec_surjective (X := A.toGS) (Y := A.toGS) g
    intro h
    exact degrees (up_polar Λ induced) f ((polar_test f).mp h)
  self := by
    rw [spec_poly]
    exact (PA.spec_isAdjoint PA U U).mpr selfAdjoint
  theta_polar := by rw [spec_poly]; exact (polar_test _).mpr theta_pol

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
