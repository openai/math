module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarEstimates
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Dyadic

/-!
# Cost estimates in Nonstandard
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability
open Nonstandard

variable [M : World] [Arith M]

instance complexReadout : Readout (★ℝ) (★ℂ) :=
 ⟨{ toFun := cnorm
    map_mul' := ComplexAPI.cnorm_mul
    nonneg' := ComplexAPI.cnorm_nonneg
    add_le' := ComplexAPI.cnorm_add_le
    eq_zero' := fun _ => ComplexAPI.cnorm_eq_zero }⟩

lemma abv_cnorm (z) : abv (★ℝ) z = cnorm z := rfl

variable [TwoAdic M]

instance qtReadout : Readout (★ℝ) (★ℚ_[2]) :=
 ⟨{ toFun := qtNorm
    map_mul' := TwoAdic.norm_mul
    nonneg' := TwoAdic.nonneg
    add_le' := TwoAdic.add_le
    eq_zero' := TwoAdic.eq_zero }⟩

instance ztReadout : Readout (★ℝ) (★ℤ_[2]) :=
 ⟨{ toFun := ztNorm
    map_mul' := by simp [TwoAdic.coer, coeAP, TwoAdic.norm_mul]
    nonneg' := by simp [TwoAdic.coer, TwoAdic.nonneg]
    add_le' := by simp [TwoAdic.coer, coeAP, TwoAdic.add_le]
    eq_zero' := fun x => by
      rw [TwoAdic.coer,TwoAdic.eq_zero]
      exact map_eq_zero_iff (algebraMap _ (★ℚ_[2])) TwoAdic.injective }⟩

lemma abv_qtNorm (z) : abv (★ℝ) z = qtNorm z := rfl
lemma abv_ztNorm (z) : abv (★ℝ) z = ztNorm z := rfl

end OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard in
example : ∀ᵂ M, ∀ x : ★ℂ, abv (★ℝ) x ≥ 0 := by
  eventually M =>
  transfer
  exact norm_nonneg
