module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.TaylorEffective
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Proof
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.TaylorResult

/-! # Rank and leading coefficient: computability -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

theorem effective : Effective :=
  Abacus.of_result result

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
