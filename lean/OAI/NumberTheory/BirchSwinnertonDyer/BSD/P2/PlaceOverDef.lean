module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteDefs

/-! The fibre over a rational place. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Absolute places over the given rational place. -/
abbrev PlaceOver (v : Place ℚ) := {x : AbsPlace // x.base = v}

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
