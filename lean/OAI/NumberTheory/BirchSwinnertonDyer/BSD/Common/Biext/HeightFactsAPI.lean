module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.HeightFacts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightFactsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

theorem Biext.heightFacts {K L : Type} [Field K] [Field L] [NumberField L] [Places L]
    {A B : GS K} [A.IsAV] [B.IsAV] (P : Biext A B) (i : K →+* L) : P.HeightFacts i := by
  exact Biext.heightFacts_impl P i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
