module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Moments
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Calibration.EvalTest

/-!
# Mixed moments along a passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace PlaceBridge

open Calibration _root_.MeasureTheory

variable {S : Arith} {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {br : PlaceBridge p v w}


private theorem multi [GoodModelAPI] [EvalSimplex] (br : PlaceBridge p v w)
    (l : List (Probe p v)) :
    Test br (fun i => (l.map fun P => length (v i) (P.X i).obj).prod)
      ((l.map fun P => length w (P.win br).obj).prod) := by
  induction l with
  | nil => exact Test.one _
  | cons P l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (test_window br P.q P.a P.b P.X).mul ih

private theorem prod_apply {S : Arith} {w : S.Place} {α : Type*} (e : w.Eval)
    (l : List α) (X : α → S.C) :
    (l.map fun j => length w (X j)).prod e = (l.map fun j => e.len (X j)).prod := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.map_cons,List.prod_cons,ContinuousMap.mul_apply,ih]; rfl

theorem moments [GoodModelAPI] [EvalSimplex] (br : PlaceBridge p v w) : br.Moments := by
  intro l
  simpa only [prod_apply] using (multi br l).average

end PlaceBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
