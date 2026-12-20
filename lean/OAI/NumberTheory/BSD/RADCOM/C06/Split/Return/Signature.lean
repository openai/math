module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Retention
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

namespace OAI.NumberTheory.BSD.RADCOM.Split

public class RetentionTheory : Prop where
  returnsRetained (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Monster] : ReturnsRetained W

end OAI.NumberTheory.BSD.RADCOM.Split
