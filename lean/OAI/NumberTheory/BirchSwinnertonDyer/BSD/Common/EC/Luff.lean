module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.LuffImpl

/-!
The alternating form in Betti coordinates. Uses the complex orientation
and fixed period basis; J(i,j) = ∫ d_i ∪ d_j, dual classes to the basis.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Matrix Matrix
public noncomputable section

variable (E : EC ℚ)

/-- The oriented alternating matrix. -/
noncomputable def luff : Matrix E.cofShape E.cofShape ℤ := by
  exact E.luffImpl

theorem luff_transpose : E.luffᵀ = -E.luff := by
  exact E.luffImpl_transpose

theorem luff_mul_self : E.luff * E.luff = -1 := by
  exact E.luffImpl_mul_self

theorem det_luff : E.luff.det = 1 := by
  exact E.det_luffImpl

theorem luff_act (p : Nat.Primes) (g : GalAbs ℚ) :
    (E.cof.act p g)ᵀ * E.luff.castInt ℤ_[p] * E.cof.act p g =
      (cyc ℚ p g : ℤ_[p]) • E.luff.castInt ℤ_[p] := by
  exact E.luffImpl_act p g

theorem luff_conj :
    E.cof.conjᵀ * E.luff * E.cof.conj = -E.luff := by
  exact E.luffImpl_conj

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
