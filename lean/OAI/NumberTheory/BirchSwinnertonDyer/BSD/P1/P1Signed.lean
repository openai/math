module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedOrder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinSigned


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem signedOrder_reflect (r : Irr Gal(K/ℚ)) (s : ℂ) :
    signedOrder r (1 - conj s) = signedOrder r s := by
  exact Impl.signedOrder_reflect r s

theorem signedOrder_star (r : Irr Gal(K/ℚ)) (s : ℂ) :
    signedOrder (star r) s = signedOrder r (conj s) := by
  exact Impl.signedOrder_star r s

theorem signedOrder_summable (r : Irr Gal(K/ℚ)) :
    Summable fun s => |(signedOrder r s : ℝ)| / (1 + |s.im|)^2 := by
  exact Impl.signedOrder_summable r

theorem signedOrder_one_nonneg (s : ℂ) :
    0 ≤ signedOrder (K := K) 1 s := by
  exact Impl.signedOrder_one_nonneg s

theorem signedOrder_one_real (x : ℝ) :
    signedOrder (K := K) 1 x = 0 := by
  exact Impl.signedOrder_one_real x

theorem mult_star (r : Irr Gal(K/ℚ)) (y : ℝ) :
    mult (star r) y = mult r (-y) := by
  rw [mult, mult, signedOrder_star, conj_center]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
