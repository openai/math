module
public import OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Service
public import OAI.NumberTheory.RankCircuits.XL.Modularity
import OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Atlas
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Atlas

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.ST

public theorem provideRankinService (modularity : OAI.NumberTheory.RankCircuits.XL.Modularity) :
    RankinService where
  bound E := by
    obtain ⟨A,h,he⟩ := OAI.NumberTheory.BSD.RADCOM.C09.exists_atlas modularity E
    exact Rankin.rankinBound_of_atlas A h _ he

end OAI.NumberTheory.BSD.RADCOM.ST
