module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.NumberTheory.Langlands.TensorOp
import OAI.NumberTheory.Langlands.OpExact

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open CategoryTheory.Langlands
open scoped Ac

public theorem measured_op (K : Ac.{0}) [Tensor K] [Abel K] [Measured K] [TensorMeasured K] :
    TensorMeasured K.op where
  len_tObj X Y := len_tObj X.unop Y.unop
  len_tUnit' := len_tUnit K
  tLeft_exact X := (tLeft X.unop).exact_op.mpr (tLeft_exact _)
  tRight_exact X := (tRight X.unop).exact_op.mpr (tRight_exact _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
