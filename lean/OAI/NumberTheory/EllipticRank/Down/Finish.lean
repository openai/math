module
public import OAI.NumberTheory.EllipticRank.Down.Activate
public import OAI.NumberTheory.EllipticRank.Desk.Result
public import OAI.NumberTheory.RankCircuits.Arithmetic
public import OAI.NumberTheory.RankCircuits.SQ.Passage
public import OAI.NumberTheory.RankCircuits.VF.Producer
import OAI.NumberTheory.EllipticRank.Down.Test
import OAI.NumberTheory.RankCircuits.SQ.Transfer.Close
import OAI.NumberTheory.RankCircuits.SQ.Book.Tight
import OAI.NumberTheory.RankCircuits.WFlags.Honor
import OAI.NumberTheory.RankCircuits.SQ.Endgame.Close
import OAI.NumberTheory.RankCircuits.SQ.VF.Close
import OAI.NumberTheory.RankCircuits.VF.Forge.Solver
import OAI.NumberTheory.RankCircuits.MW.Breeze.Coupons

namespace OAI.NumberTheory.EllipticRank.Down
open OAI.NumberTheory.RankCircuits

public theorem finish [PlaceAPI] (hp : PNT.Effective) (setup : Desk.Arranges)
    (activate : [SQ.Passage] → [VF.Producer] → Activate) : Arithmetic := by
  have := SQ.soundness
  have := SQ.tight
  have := SQ.passagePlus
  have := SQ.Eng.engine
  have := SQ.vfSweep
  have := VF.Forge.solver
  exact arithmetic hp setup activate MW.Breeze.coupons

end OAI.NumberTheory.EllipticRank.Down
