module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Signed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (r : Irr Gal(K/ℚ))

theorem signedOrder_center (y : ℝ) :
    signedOrder r (center y) = mult r y := by
  exact (Int.toNat_of_nonneg (signedOrder_nonneg r _)).symm

theorem signedOrder_not_center {s} (h : s ∉ Set.range center) :
    signedOrder r s = 0 := by
  exact not_not.mp (fun h' => h ⟨_, center_im_eq (signedOrder_location h')⟩)

theorem mult_summable : Summable fun y => (mult r y : ℝ) / (1 + |y|)^2 := by
  simpa [Function.comp_def, signedOrder_center] using
    (signedOrder_summable r).comp_injective center_injective

theorem mult_one_zero : mult (K := K) 1 0 = 0 := by
  have h := signedOrder_one_real (K := K) (1/2)
  rw [show ((1/2 : ℝ) : ℂ) = center 0 by simp [center], signedOrder_center] at h
  exact_mod_cast h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
