module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormContinuous

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open scoped Analytic

variable {K : Type} [Field K] {F : Type} [NormedField F] {ι : Type} [Finite ι]

namespace Biext
variable {A B : GS K} [A.IsAV] [B.IsAV]
  (P : Biext A B) (q : ι → B.pts K) (f : K →+* F)

theorem continuous_blochLog : Continuous (P.blochLog q f) :=
  continuous_pi fun i => (P.continuous_logNorm f).comp ((P.blochFrame q i).continuous_app f)

end Biext

theorem AV.continuous_blochLog (A : AV K) (q : ι → A.dual.pts K) (f : K →+* F) :
    Continuous (A.blochLog q f) :=
  A.poincare.continuous_blochLog q f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
