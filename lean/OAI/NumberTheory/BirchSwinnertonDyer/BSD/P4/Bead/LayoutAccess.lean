module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.LayoutImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Layout

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

public theorem dressIso_access {C : Context} (B : Bead C) (w τ L) :
    B.dressIso w τ L = LayoutImpl.dressIso B w τ L := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
