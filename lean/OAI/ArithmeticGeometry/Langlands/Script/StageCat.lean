module

public import OAI.ArithmeticGeometry.Langlands.Script.Scalar
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Bundling Script stage categories
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

/-- Structures used on Script stage categories. -/
structure StageCat where
  cat : Ac.{0}
  [tensor : Tensor cat]
  [abel : Abel cat]
  [scalar : Scalar cat]
  [ts : TensorScalar cat]
  [measured : Measured cat]
  [tm : TensorMeasured cat]
  [ql : QLinear cat]

namespace StageCat

attribute [instance] tensor abel scalar ts measured tm ql

end StageCat

end OAI.ArithmeticGeometry.Langlands.Script
