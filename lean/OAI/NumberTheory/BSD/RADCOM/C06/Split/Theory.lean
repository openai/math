module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

/-!
# Splitting service
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

class SplittingTheory : Prop where
  splitting (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster] : Splitting W.N

end OAI.NumberTheory.BSD.RADCOM
