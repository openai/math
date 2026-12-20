module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Rotor
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law

/-! # Rotor service -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

class RotorService : Prop where
  out (s : Kit) [s.Law] : s.RotorLaw

end OAI.NumberTheory.BSD.RADCOM.C10
