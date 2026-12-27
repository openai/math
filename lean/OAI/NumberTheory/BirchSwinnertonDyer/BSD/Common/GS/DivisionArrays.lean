module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray.DivisionEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DivisionArraysImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace GS

variable {I : Type}

open BoundedArray

/-- Bounded lifts of simultaneous divisions of points of a split
semiabelian variety. The array gives an algebraic lift bounded
simultaneously at all places, with a bounded denominator. -/
theorem divisionArrays (G : GS (AlgebraicClosure ℚ)) [G.IsSplitSemiAV]
    (x : I → G.pts (AlgebraicClosure ℚ)) (m : I → ℕ)
    (hm : ∀ i, 0 < m i)
    (hf : (Set.range fun i => m i • x i).Finite) :
    ∃ y : G.pts (R I), ∀ i, G.mapPts (R.eval i) y = x i := by
  exact G.divisionArrays_impl x m hm hf

theorem divisionArrays_rat (G : GS ℚ)
    [(G.bc (algebraMap ℚ (AlgebraicClosure ℚ))).IsSplitSemiAV]
    (x : I → G.pts (AlgebraicClosure ℚ)) (m : I → ℕ)
    (hm : ∀ i, 0 < m i)
    (hf : (Set.range fun i => m i • x i).Finite) :
    ∃ y : G.pts (R I), ∀ i, G.mapPts (R.evalRat i) y = x i :=
  (G.bc (algebraMap ℚ (AlgebraicClosure ℚ))).divisionArrays x m hm hf

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
