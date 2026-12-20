module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.AbelUpTo
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Task
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.UpToIso

/-! Service bridge for universal property up to isomorphism. -/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

public theorem abelUpToTheory [AbelTheory] : AbelUpToTheory where
  extend j _ _ _ _ _ _ k _ _ _ _ := AbelTheory.extendUpToIso j k

end OAI.NumberTheory.BSD.RADCOM.Sheet
