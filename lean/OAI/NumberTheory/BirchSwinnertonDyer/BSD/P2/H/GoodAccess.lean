module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts

public section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

theorem goodBase_iff (A : Arith.{u}) [Shifts A] : GoodBase A ↔ GoodImpl A := by
  rfl

variable (A : Arith.{u}) [Shifts A] [h : Good A]

theorem Good.impl : GoodImpl A :=
  (goodBase_iff A).mp h.base

theorem Good.slope : TensorSlope A :=
  (Good.impl A).slope

theorem Good.frameCompat : FrameCompat A :=
  (Good.impl A).frameCompat

-- For the chain completeness theorem, see `Good.walk`.

theorem Good.deck : Nonempty (BitDeck A) :=
  (Good.impl A).deck

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
