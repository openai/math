module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Transport
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.HeatDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.HeatDefs

/-! Access to the implementation of elliptic pair energy. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad

open RS RS.Modular

variable {S : World} {I : Span}

lemma H_eq (P : Couple S I) :
    H P = J arena (sky P.1 P.2) / skyArea := by
  rewrite [H_rawH]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
