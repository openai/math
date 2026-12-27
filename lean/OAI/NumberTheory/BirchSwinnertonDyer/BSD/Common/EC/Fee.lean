module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away.Duet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Braid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Offdiag

/-!
# Local determinant formula, elliptic curve, off the diagonal
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open P6 P4
open Away (flume)

variable (E : EC ℚ) {p q : Nat.Primes}

theorem feeAway (hne : p ≠ q) (n : ℕ) (hn : 2 ≤ n) :
    (E.cof.shift n).feeAway p q =
      padicValRat p (E.pFactor q n) - padicValRat p (E.pFactor q (-(n : ℤ))) := by
  let M := (E.cof.shift n).atPrime q p
  have h : LinearMap.det (1 - flume M.V) = (E.pFactor q n : ℚ_[p]) :=
    (SampleSeed.ell E).det_obj hne n
  have g : LinearMap.det (1 - flume (M.V.tateDual p)) = (E.pFactor q (-(n : ℤ)) : ℚ_[p]) :=
    (SampleSeed.ell E).det_twist hne _ _
      (E.dualTwist q p n (E.cof.shiftIso n q p))

  have nz (m : ℤ) (hm : m ≠ -1) : (E.pFactor q m : ℚ_[p]) ≠ 0 :=
    Rat.cast_ne_zero.mpr ((SampleSeed.ell E).compatible.pFactor_ne_zero q hm)
  exact (Away.duet M.V hne M.zLattice
    (h.trans_ne (nz _ (by omega))) (g.trans_ne (nz _ (by omega)))).trans
      (congrArg₂ (· - ·)
        ((congrArg Padic.valuation h).trans (Padic.valuation_ratCast _))
        ((congrArg Padic.valuation g).trans (Padic.valuation_ratCast _)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
