module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiRoot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.GutImpl.Native


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Module Common P4
open scoped _root_.Matrix

variable (A : AV ℚ)

/-- Matrix (rows: A, columns: dual). -/
@[no_expose] noncomputable def chain : MIso A.cof.ι A.dual.cof.ι ℤ := by
  exact GutImpl.chain A

theorem chain_simil (p : Nat.Primes) (g) :
    (A.cof.act p g)ᵀ * (chain A).val.castInt ℤ_[p] * A.dual.cof.act p g =
      (cyc ℚ p g).val • (chain A).val.castInt ℤ_[p] := by
  exact GutImpl.chain_simil A p g

theorem chain_mod (x y) (n : ℕ) [NeZero n] :
    bettiRootUnit n ^ (x ⬝ᵥ (chain A).val *ᵥ y) =
      A.poincare.weil (algebraMap ℚ (AlgebraicClosure ℚ)) n
        (A.emptyMotive.endpoint n x) (A.dual.emptyMotive.endpoint n y) := by
  exact GutImpl.chain_mod A x y n

theorem chain_exp (x y) (n : ℕ) [NeZero n] :
    Complex.exp (2 * Real.pi * Complex.I / n) ^ (x ⬝ᵥ (chain A).val *ᵥ y) =
      (A.poincare.weil (algebraMap ℚ ℂ) n
        (A.expOver ℂ ((n : ℂ)⁻¹ • A.perZ x))
        (A.dual.expOver ℂ ((n : ℂ)⁻¹ • A.dual.perZ y))).val := by
  exact GutImpl.chain_exp A x y n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
