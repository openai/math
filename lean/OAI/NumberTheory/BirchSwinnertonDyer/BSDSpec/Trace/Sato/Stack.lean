module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark

/-!
# A family indexed by ℓ and embedding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open Matrix

abbrev Stack (G n : Type) [Group G] [Fintype n] [DecidableEq n] :=
  View → G →* GL n ℂ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
