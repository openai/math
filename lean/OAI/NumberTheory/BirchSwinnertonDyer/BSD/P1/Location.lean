module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Signed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location.Sign


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Location (Proposition `location`). -/
theorem signedOrder_location {r : Irr Gal(K/ℚ)} {s : ℂ} (h : signedOrder r s ≠ 0) :
    s.re = 1 / 2 := by
  exact Location.locate h

theorem signedOrder_nonneg (r : Irr Gal(K/ℚ)) (s : ℂ) :
    0 ≤ signedOrder r s := by
  exact Location.nonneg r s

theorem mult_eq_signedOrder (r : Irr Gal(K/ℚ)) (y : ℝ) :
    (mult r y : ℤ) = signedOrder r (center y) :=
  Int.toNat_of_nonneg (signedOrder_nonneg ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
