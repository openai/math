module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RankRaw

/-! Shorthand for the basic tame system in a coefficient context. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Log

/-- Plot tameness on integral projectives, in actual coordinates. -/
abbrev Context.tame (C : Context) : TameSys (Raw C.R.A) :=
  Raw.tameSys C.R.plot

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
