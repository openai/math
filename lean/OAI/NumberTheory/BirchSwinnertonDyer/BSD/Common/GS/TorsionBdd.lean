module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddFamilies
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import Mathlib.Analysis.Normed.Field.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochBoundedImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- Torsion points of a split semiabelian variety are bounded. -/
theorem GS.bddFamilies_torsion {K F ι : Type} [Field K] [NormedField F]
    (G : GS K) [G.IsSplitSemiAV] (f : K →+* F) (x : ι → G.pt f)
    (hx : ∀ i, IsOfFinAddOrder (x i)) :
    x ∈ G.bddFamilies f ι := by
  exact G.bddFamilies_torsion_impl f x hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
