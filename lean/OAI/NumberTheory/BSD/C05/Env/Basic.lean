module

public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.BSD.Cat.Mat.KLin

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05
open ShaFiniteness Stage

/-- Tensor rank category over `Kalg`. Completeness (`C.Full`) when needed
is a separate assumption. -/
structure Env where
  C : Stage
  [strict : C.Strict]
  [bounded : C.Bounded]
  [tensor : C.Tensor]
  [tensorFlat : C.TensorFlat]
  [tensorVol : C.TensorVol]
  k : C.KLin Kalg

namespace Env

attribute [instance] strict bounded tensor tensorFlat tensorVol

/-- Convenience constructor with instances via typeclass search. -/
@[implicit_reducible] def of (C : Stage) [C.Strict] [C.Bounded] [C.Tensor]
    [C.TensorFlat] [C.TensorVol] (k : C.KLin Kalg) : Env where
  C := C
  k := k

/-- Forget tensor compatibility. -/
abbrev scalars (A : Env) : A.C.Scalars Kalg := A.k.toScalars

end Env
end OAI.NumberTheory.BSD.C05
