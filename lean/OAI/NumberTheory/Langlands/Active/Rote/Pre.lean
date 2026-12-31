module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.ChangeCoeff

/-! # Restricting coefficients in an active trial -/

public section
namespace OAI.NumberTheory.Langlands.Active

variable {N M K C : Ac.{0}} [Tensor N] [Tensor M] [Tensor K]
    [Abel N] [Abel M] [Abel C] [Measured N] [Measured M] [Measured C]
    {F : AF K C} {a : Active F} {j : TFun N M} {r : TFun M K}

theorem Rote.pre [Law.PortCriterion] [TensorMeasured N]
    (h : a.Rote r) (hj : j.External) : a.Rote (j.seq r) :=
  fun {_} n g => (h n g).pull hj

end OAI.NumberTheory.Langlands.Active
