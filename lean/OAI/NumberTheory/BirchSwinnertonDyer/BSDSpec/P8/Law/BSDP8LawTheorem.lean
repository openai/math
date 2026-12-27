module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawTheorem

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.Elliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Full

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law

public theorem centralValues : CentralValues where
  law _ p P h := BSD.P8.Law.conclusions _ h.av.av.prices p P h
  elliptic := hypotheses_ec

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law
