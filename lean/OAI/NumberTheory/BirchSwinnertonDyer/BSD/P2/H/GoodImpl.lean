module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Walk

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BasicShifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Compat

@[expose] public section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

structure GoodImpl (A : Arith.{u}) [Shifts A] : Prop where
  slope : TensorSlope A
  deck : Nonempty (BitDeck A)
  frameCompat : FrameCompat A
  walk : ChainComplete A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
