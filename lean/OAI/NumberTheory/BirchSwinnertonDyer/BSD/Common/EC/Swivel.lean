module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Turn

/-!
# Gauss sum identity for a primitive twist
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

variable (E : EC ℚ) {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}

-- Proof from OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Elliptic.
theorem gauss_swipe (hp : χ.IsPrimitive) (b) :
    gaussSum χ ZMod.stdAddChar * swipe χ⁻¹ b = χ b := by
  symm
  have h := congrFun (ZMod.dft.symm_apply_apply χ) b
  rw [← h, ZMod.invDFT_apply, swipe, ZMod.dft_apply, smul_eq_mul, ← mul_div_assoc,
    div_eq_inv_mul, Finset.mul_sum (a := gaussSum ..)]
  refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.neg _) _ _ fun a => ?_)
  rw [hp.fourierTransform_eq_inv_mul_gaussSum]
  simp
  ring

theorem hue_one_gauss (hp : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar * E.hue χ⁻¹ 1 =
      ∑ a : (ZMod d)ˣ, χ a * E.bob (a.val.val / d : ℚ) := by
  rw [hue_one_formula, Finset.mul_sum]
  simp_rw [← mul_assoc, gauss_swipe hp]
  symm
  exact Fintype.sum_of_injective Units.val Units.val_injective _ _
    (fun a ha => by rw [MulChar.map_nonunit _ ha, zero_mul]) (fun _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
