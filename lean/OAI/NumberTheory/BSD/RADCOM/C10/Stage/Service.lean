module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.WingReturn

/-!
# First variation services
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

class FirstVarService : Prop where
  out (s : Kit) [s.Law] : s.FirstVar

class WingLiftService : Prop where
  out (s : Kit) [s.Law] [s.WingReturn] : s.WingLift

end OAI.NumberTheory.BSD.RADCOM.C10
