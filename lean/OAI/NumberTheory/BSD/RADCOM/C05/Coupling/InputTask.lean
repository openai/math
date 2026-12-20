module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Input
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge

namespace OAI.NumberTheory.BSD.RADCOM.C05

public class CouplingInputTheory : Prop where
  input (T : Tower) [T.Laws] [T.Levels] [T.Bridge] : T.CouplingInput

end OAI.NumberTheory.BSD.RADCOM.C05
