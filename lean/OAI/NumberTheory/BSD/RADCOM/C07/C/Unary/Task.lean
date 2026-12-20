module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

/-!
# Unary rotation task
-/

namespace OAI.NumberTheory.BSD.RADCOM.Rot

public class UnaryTheory : Prop where
  universal {T : Tower} [T.Laws] {W : Coh} [W.Core] [W.Linear KB]
    [W.Dense] [W.Trimmed] [W.Monster] [W.Scaled] {Y : Tests T W.N}
    (h : Y.Good) : Universal W.νη Y.g

end OAI.NumberTheory.BSD.RADCOM.Rot
