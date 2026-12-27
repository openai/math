module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Construction

/-! Pole theorem for a model of a finitely generated field. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon.Tate

theorem packet_theorem : Claim := by
  exact construction

end BSD.Moon.Tate

namespace BSDSpec.Moon

/-- Pole theorem for lisse systems. -/
theorem tateGoal : TateGoal :=
  BSD.Moon.Tate.Claim.goal BSD.Moon.Tate.packet_theorem

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
