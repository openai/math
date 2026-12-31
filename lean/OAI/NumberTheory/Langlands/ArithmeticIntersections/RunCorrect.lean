module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenRun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting.CastPrint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.EN.Solar

/-! # Reading diagrams in arithmetic -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open EN Arith Selection Meters

variable {K : LabelKit} [HaveSun]

namespace GLift

variable {R : Arith} [Full R] {N : Sky K R}
    (G : GLift N) [G.Good] (t : PosReal) {A : Lab K}

theorem solar_eval {v : R.Place} (ω : v.Eval) (x : State N.gen A) :
    v.sections.rep (v.canSun (G.gen t x)) ω = G.fiber t ω (N.fiberSun ω x) := by
  have := G.blue
  rw [G.solar, G.eval t ω _ (Sky.Good.reg_sun _ _), Sky.Good.eval_sun]

theorem solar_line (v : R.Place) (A) (r) :
    v.canSun ((G.gen t).line A r) = (G.loc t v).line A r := by
  rw [Print.line, G.solar, Solar.map_anchor]
  rfl

end GLift

namespace Sky.Screen

variable {B : Base} [Full B.R] {N : Sky K B.R} {T : Script K}
    (M : Screen B N T) (G : GLift N) [G.Good] (t : PosReal)

theorem casting (p) : (M.run G t).casting p = (M.prime p).cast (G.loc t _) := by
  have := G.blue
  refine Casting.ext _ _ (G.solar_line t _) (fun _ => rfl) ?_
  intro i h
  change (B.prime p).canSun (dilate _ (G.gen t _)) = _
  rw [← Print.map_dilate, G.solar]
  rfl

theorem castEval {p} (ω : (B.prime p).Eval)
    (hr : ∀ i : T.samples.Name p, N.reg (M.sample i)) :
    (M.run G t).castEval ω = (M.eval ω).cast (G.fiber t ω) := by
  have := G.blue
  refine Casting.ext _ _ ?_ (fun i => G.eval t ω _ (hr i)) ?_
  · intro A r
    let x := anchor N.gen A r
    change (B.prime p).sections.rep ((B.prime p).canSun (G.gen t x)) ω = _
    rw [G.solar_eval, show x = anchor N.gen A r from rfl, Solar.map_anchor]
    rfl
  · intro i h
    change (B.prime p).sections.rep ((B.prime p).canSun (dilate _ (G.gen t _))) ω = _
    rw [← Print.map_dilate, G.solar_eval]
    rfl

theorem correct_iff {p} (ω : (B.prime p).Eval)
    (hr : ∀ i : T.samples.Name p, N.reg (M.sample i)) (r m) :
    ((M.run G t).castEval ω).Correct (B.sectors ω) r (t.val * m) ↔
      (M.eval ω).stage.Correct (fun _ => dist) (B.sectors ω) r m := by
  rw [castEval _ _ _ _ hr, Acting.correct_cast]

theorem Valid.run_correct {E r m} {M : Screen B N T} (h : M.Valid E r m)
    {k : PosReal} (e : k.val = t.val * m) :
    (M.run G t).Correct E r k := by
  intro p hp ω
  rw [e, correct_iff _ _ _ _ (h.reg hp)]
  exact h.correct hp ω

end Sky.Screen

end OAI.NumberTheory.Langlands.ArithmeticIntersections
