module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reflection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
public import OAI.NumberTheory.Langlands.IsSolarOps

/-!
# Reflection via recession
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith

variable {R : Arith} [Full R] [HaveSun] [LMS.JTheory.{0}] [EvalRank]

theorem reflects (v : R.Place) : Reflects v where
  recedes _ x y := v.canSpec.tendsto_ratio x y
  disp {A} _ x e := by
    have h : IsSolar 0 0 (e.canSun.toFun (A := A)) :=
      ⟨fun y => by rw [←dist_eq_d₂,←dist_eq_d₂]; exact e.canSun.dist_zero y,
        e.canSun.map_shift, e.canSun.monotone A⟩
    have k : v.sections.rep (v.canSun x) e = e.canSun x :=
      v.canSpec.rep_app e x
    rw [k]
    exact h.displacement_base x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
