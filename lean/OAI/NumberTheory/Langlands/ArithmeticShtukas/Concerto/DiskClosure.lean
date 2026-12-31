module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Concerto
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Applause
import OAI.NumberTheory.Langlands.Fr.Observation.SimultaneousClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.FieldBook.FieldClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.ArithmeticGeometry.Langlands.WindowDescentAPI.WindowClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindow.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI.CueClosure
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.API.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ForkAPI.ForkClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.CurtainAPI.CurtainClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure

/-! Closure for Concerto. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith FundamentalCurve

attribute [local instance]
  Fr.Observation.proved
  FieldBook.proved
  haveGroupingKit
  boxBranchAPI
  EvalRank.proved
  WindowDescentAPI.proved
  Transverse.BaseStrongAPI.proved
  HaveWindow.proved
  TowerAPI.proved
  LevelSourceAPI.proved
  artinLevelAPI
  GLift.CueAPI.proved
  Rack.natTransferWorks
  Recital.API.proved
  ForkAPI.proved
  Gig.CurtainAPI.proved
  SingleLevelActionAPI.proved

public theorem Concerto.proved [GenericKit.{0}] : Concerto := by
  constructor
  intro _ _ B _ _ _ T _ _
    P K R C _ _ _ _ _ _ _ _ _ _ d _ f _ _ _ s _ m w k hk hl hm hf hv ha he hu hmo
  have := FieldBook.absorption T
  exact Gig.applause hk hl hm hf hv ha he hu hmo

end OAI.NumberTheory.Langlands.ArithmeticShtukas
