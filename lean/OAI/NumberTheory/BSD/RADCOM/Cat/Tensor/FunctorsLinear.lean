module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tensor

/-! Tensoring by an object as a linear functor. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet} [C.Tensor] {K : Type*} [Field K] [C.Linear K] [C.Compatible K]

instance tensorLeftLinear (X : C.Ob) : X.tensorLeft.Linear K where
  sca Y _ a := (sca_tensor' X Y a).symm

instance tensorRightLinear (X : C.Ob) : X.tensorRight.Linear K where
  sca Y _ a := (sca_tensor Y X a).symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
