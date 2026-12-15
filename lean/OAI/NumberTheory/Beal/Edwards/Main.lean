module

public import OAI.NumberTheory.Beal.ReducedPowers
public import OAI.NumberTheory.Beal.Cyclic.DegreeSix
public import OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

import OAI.NumberTheory.Beal.Edwards.Bridge
import OAI.NumberTheory.Beal.Edwards.Descent
import OAI.NumberTheory.Beal.Edwards.Sound

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

public theorem exclude345 (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve) :
    Exclude 3 4 5 := by
  refine via_bad d6 d12 ?_
  intro z y bad
  obtain ⟨_,_,_,_,o⟩ := descent bad
  exact Search.impossible o

end OAI.NumberTheory.Beal.Edwards
