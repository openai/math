module

public import OAI.NumberTheory.Langlands.DG.Db
public import OAI.NumberTheory.Langlands.DG.Db.Base
import OAI.NumberTheory.Langlands.DG.Db.Quotient
import OAI.NumberTheory.Langlands.DG.Db.FromTw
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! Assemble derived category results, with deeper dg inputs activated. -/

public section

namespace OAI.NumberTheory.Langlands.DG.Db

theorem base : Base := by
  let := moritaLaw
  exact fromTw tw.ι_gen tw.ι_qff (fun D => tw.pre_ι D)

theorem law : Law := by
  let := roofLaw
  let := base
  exact mk

end OAI.NumberTheory.Langlands.DG.Db
