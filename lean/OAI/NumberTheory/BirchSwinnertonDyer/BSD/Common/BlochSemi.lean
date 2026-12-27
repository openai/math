module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochSemiImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {ι : Type} [Finite ι]

namespace Biext

theorem smoothExact {R : Type} [CommRing R] {G H : GS R}
    (P : Biext G H) (q : ι → H.pts R) :
    GS.SmoothExact (P.blochIncl q) (P.blochProj q) := by
  exact smoothExact_impl P q

theorem bloch_isSplitSemiAV {K : Type} [Field K] {G H : GS K} [G.IsAV]
    (P : Biext G H) (q : ι → H.pts K) :
    (P.bloch q).IsSplitSemiAV := by
  exact bloch_isSplitSemiAV_impl P q

attribute [instance] bloch_isSplitSemiAV

end Biext

theorem AV.bloch_smoothExact {K : Type} [Field K] (A : AV K) (q : ι → A.dual.pts K) :
    GS.SmoothExact (A.blochIncl q) (A.blochProj q) :=
  A.poincare.smoothExact q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
