module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Porter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Via

/-!
# The static spectator transporter

Implemented in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Via`; see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessVia` for the accessor.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

noncomputable def porter (e : Epoch) :
    Porter e := by
  exact (Make.porterSeal e).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
