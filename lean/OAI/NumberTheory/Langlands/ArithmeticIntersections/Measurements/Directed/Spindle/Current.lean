module
public import OAI.NumberTheory.Langlands.Still
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open CategoryTheory.Langlands
open scoped Ac
open Arith

variable (A : Arith)

def current (v : {x : ℝ // 0 < x}) : TFun A.B (A.scale v).B where
  obj X := X.scale v
  map f := f
  map_aid _ := rfl
  map_add _ _ := rfl
  map_seq _ _ := rfl
  mul _ _ := .refl _
  unit := .refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

theorem gentle_current (v) : Gentle (current A v) where
  rk _ := rfl
  neutral X := (X.scale_neutral v).mpr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
