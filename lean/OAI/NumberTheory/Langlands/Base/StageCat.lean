module

public import OAI.ArithmeticGeometry.Langlands.Script.StageCat
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Base.Scalar

/-!
# The generic fiber as a Script stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections ArithmeticGeometry.Langlands.Script ED
open scoped Ac

variable (B : Base) [B.Valid]

def integralUnit : K0 →+* Mor (tUnit B.R.C) (tUnit B.R.C) where
  toFun := B.scalar
  map_zero' := by exact (AddMonoidHom.mk' _ B.scalar_add).map_zero
  map_add' := by exact B.scalar_add
  map_one' := by exact B.scalar_one
  map_mul' := by intro x y; rw [mul_comm]; exact B.scalar_mul y x

def genericUnit : K0 →+* Mor (tUnit B.R.G) (tUnit B.R.G) :=
  B.R.ηT.mapUnitHom.comp B.integralUnit

/-- Script stage category. Scalar action from arithmetic constants. -/
@[instance_reducible] def stageCat : StageCat where
  cat := B.R.G
  scalar := Scalar.ofUnit B.genericUnit
  ts := Scalar.tensorScalar_ofUnit _

end OAI.NumberTheory.Langlands.Base
