module

public import OAI.NumberTheory.Langlands.Moment
public import OAI.NumberTheory.Langlands.Base.Rigidity.BraidRigidity
import OAI.NumberTheory.Langlands.Base.Collection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Spindle
import OAI.NumberTheory.Langlands.Base.HaveDual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Dual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ArtinAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PriceClosureAggregate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidContactClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixProof

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections FundamentalCurve

attribute [local instance]
  Arith.HaveCanSpec.proved
  Arith.HaveTiltTrick.proved
  Arith.haveGroupingKit
  Mixed.Finish.haveSpindle
  Base.haveDual
  Mixed.Finish.dualSpindleAPI
  Tape.Label.artinAPI
  HaveTapeTransfer.proved
  modesTheory
  waveTheory
  Jet.SetupAPI.proved
  SlotsAPI.proved
  Price.aggregateTheory
  artinComparison
  contactTheory
  artinLevelAPI
  Arith.descentAPI
  BaseDescentAPI.proved
  Arith.TotalOnKit.proved
  Arith.SlopeTensor.proved
  Arith.PrefixKit.proved

public theorem collected (B : Base) [B.Valid] :
    B.Prelim ∧ (B.Rigidity → B.MomentLaw) := by
  exact collect B

end OAI.NumberTheory.Langlands.Base
