module
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.WingReturn
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.FreezeLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Law

/-! # Recovery and variational services -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

class ReturnService : Prop where
  pos (s : Kit) [s.Law] : s.PosReturn
  wing (s : Kit) [s.Law] : s.WingReturn

class FreezeService : Prop where
  out (s : Kit) [s.Law] [s.FirstVar] : s.Freeze

class RecoveryService : Prop where
  out (s : Kit) [s.Law] [s.FirstVar] [s.WingLift] : s.Recovery

class EndpointService : Prop where
  out (s : Kit) [s.Law] [s.CostLimit] : s.EndpointLaw

class VarService : Prop where
  out (s : Kit) [s.Law] [s.FirstVar] [s.Recovery] : s.Var

end OAI.NumberTheory.BSD.RADCOM.C10
