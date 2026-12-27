module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BiextTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open scoped Analytic

theorem Biext.continuous_logNorm {K : Type} [Field K] {F : Type} [NormedField F]
    {A B : GS K} [A.IsAV] [B.IsAV] (P : Biext A B) (f : K →+* F) :
    Continuous (P.logNorm f) := by
  exact P.continuous_logNorm_impl f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
