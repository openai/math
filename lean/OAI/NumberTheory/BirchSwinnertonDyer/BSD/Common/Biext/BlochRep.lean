module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochRaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochRepImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

theorem blochRepresentable {R : Type} [CommRing R] {G H : GS R} {ι : Type} [Finite ι]
    (P : Biext G H) (q : ι → H.pts R) : P.BlochRepresentable q := by
  exact blochRepresentable_impl P q

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
