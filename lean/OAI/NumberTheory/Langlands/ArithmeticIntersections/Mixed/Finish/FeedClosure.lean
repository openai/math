module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Feed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Average
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AggClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SpecWin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WinClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Width
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.Base.HaveHome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureOfferAPI

/-!
# FeedClosure closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem feed : Feed := by
  exact
    { grouping := Arith.haveGroupingKit
      canSpec := Arith.HaveCanSpec.proved
      avg := avgHubAPI
      agg := aggAPI
      transfer := hubTransferAPI
      home := Base.haveHome
      width := First.widthTheory
      resonance := resonanceTheory
      offer := First.offerAPI
      limitSpec := Arith.LimitSpecAPI.proved
      specWin := haveSpecWin
      window := windowAPI }

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
