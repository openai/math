module

public import OAI.NumberTheory.Langlands.BraidPersistence
import OAI.NumberTheory.Langlands.CarryArch
import OAI.NumberTheory.Langlands.Base.Preserves.ArtinExtend
import OAI.NumberTheory.Langlands.FundamentalCurve.MomentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactPersistenceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem compactPersistenceAPI : CompactPersistenceAPI := by
  let := momentTheory
  let := contactPersistenceAPI
  let := artinLevelAPI
  let := Arith.EvalMPAPI.proved
  exact Base.compact_persistence (fun B _ => ArtinLevelAPI.level B _)
    (fun hp _ => hp.artin_extend _)

end OAI.NumberTheory.Langlands.FundamentalCurve
