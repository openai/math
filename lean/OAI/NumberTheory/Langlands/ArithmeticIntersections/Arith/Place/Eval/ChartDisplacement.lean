module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalLat
public import OAI.NumberTheory.Langlands.SingularAPI
public import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.FormalEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateConvolution
import OAI.NumberTheory.Langlands.BLDisplacement

/-! # Evaluated displacement law as connector singular law -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open Probability.Langlands
open scoped Ac
open BL BF

variable {R : Arith} {v : Place R} [v.Central] [BFSingAPI v.Tors]
variable (e : v.Eval)

theorem disp_chart {A : R.Bundle} {X Y : R.B}
    (x y : v.Lat A)
    (i : IsoA (v.atL X) (v.atL A.inB))
    (j : IsoA (v.atL Y) (v.atL A.inB))
    (hi : act (v.bounded.iso i) (base (v.formalF X)) = v.formalLat _ x)
    (hj : act (v.bounded.iso j) (base (v.formalF Y)) = v.formalLat _ y) :
    v.singLaw e (j.hom ≫ₐ i.inv) = e.disp x y := by
  change BF.singLaw e.length ((v.bounded.iso j).hom ≫ₐ (v.bounded.iso i).inv) = _
  apply (isSingLaw _ _).callSecants.measure_unique
  have h := callSecants_callPayoff (e.integrable_disp x y)
  convert h using 1
  ext t
  let I : IsoA (bd _ (v.formalF X)) (bd _ (v.formal A)) := v.bounded.iso i
  let J : IsoA (bd _ (v.formalF Y)) (bd _ (v.formal A)) := v.bounded.iso j
  change act I _ = _ at hi
  change act J _ = _ at hj
  have hc := singCall_chart e.length (aid _) t J I
  rw [Mor.aid_seq, push_aid, Length.bGap_sup, hi, hj, ← shift_eq_move,
    ← v.formalLat_shift, e.bGap_formalLat, inf_comm] at hc
  rw [e.call_disp]
  exact hc

theorem displacement_chart [LMS.RevalueAPI.{0}] {A : Row R.B} {X Y : R.B}
    (x y : v.Lat A.bdl)
    (i : IsoA (v.atL X) (v.atL A.obj))
    (j : IsoA (v.atL Y) (v.atL A.obj))
    (hi : act (v.bounded.iso i) (base (v.formalF X)) = v.formalLat _ x)
    (hj : act (v.bounded.iso j) (base (v.formalF Y)) = v.formalLat _ y) :
    v.singLaw e (j.hom ≫ₐ i.inv) =
      ENNReal.ofReal A.dim • displacement (e.pt x) (e.pt y) :=
  (e.disp_chart x y i j hi hj).trans (e.disp_eq_displacement x y)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
