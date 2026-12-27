module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element.ElementLanguage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element.Existence.ElementExistence

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element

theorem exists_model (P : Probe) : Nonempty (language P).Model := by
  exact Existence.exists_model P

noncomputable opaque model (P : Probe) : (language P).Model :=
  Classical.choice (exists_model P)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element
