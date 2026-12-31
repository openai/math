module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenRun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.RailBasic

import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith EN Selection ProbabilityTheory

variable {K : LabelKit} [HaveSys]

namespace GLift

variable {R : Arith} [Coherent R] {N : Sky K R} (G : GLift N) [G.Sound]
  (t : PosReal) {A : Lab K}

theorem marginal (x : State N.gen A) :
    displacement 0 (G.gen t x) = gaussianReal 0 (dist (G.gen t x) 0 ^ 2).toNNReal := by
  simpa only [Print.map_zero, Print.norm_sq, dist_comm (0 : State N.gen A)] using G.genLaw t 0 x

theorem fiberMarginal {v : R.Place} (ω : v.Eval) (x : State (N.fiber ω) A) :
    displacement 0 (G.fiber t ω x) =
      gaussianReal 0 (dist (G.fiber t ω x) 0 ^ 2).toNNReal := by
  simpa only [Print.map_zero, Print.norm_sq, dist_comm (0 : State (N.fiber ω) A)] using
    G.fiberLaw t ω 0 x

theorem levelBudget (x : State N.gen A) {H : ℝ} (h : ↑t.val * N.height x ≤ H) :
    LevelBudget (G.gen t x) H := by
  intro s
  change -(G.row t A).bdl.d ((G.flag t x).ge s) ≤ _
  by_cases hz : x = 0
  · subst x
    rw [flag_zero, Print.map_zero]
    simp
    rw [Score.zero_def, Score.ge_constant]
    split
    · simpa only [(G.neutral t A).deg, EReal.coe_zero] using (G.row t A).bdl.deg_le_d_top
    · simp
  · rw [G.level t x hz, Print.norm_sq, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (gaussianPDFReal_nonneg ..))

theorem line_clear (A) (s) : R.rowCost ((G.gen t).line A s) = 0 := by
  let := G.blue
  let W := N.world Empty.elim
  have hz : N.height (anchor N.gen A s) = 0 :=
    (WorldLaw.height_warm (W := W) 0 s).trans (WorldLaw.height_zero A)
  rw [Print.line, G.height, hz, mul_zero]

theorem lines : LineReq (G.gen t).line (fun A => t.val * N.gen.rate A) where
  rail := (G.gen t).rail
  speed := (G.gen t).line_sq
  gaussian _ _ := G.marginal t _
  clear := G.line_clear t

end GLift

namespace Sky.Screen.Valid

variable {B : Base} [Coherent B.R] {N : Sky K B.R} {T : Meters.Script K}
    {M : Screen B N T} {E r m} (h : M.Valid E r m)
    (G : GLift N) [G.Sound] (t : PosReal)

include h

omit [Coherent B.R] [HaveSys] in
private theorem mul_height {k : PosReal} (e : k.val = t.val * m)
    (i) (b : ℝ) (hb : b ∈ T.shots.budget i) :
    ↑t.val * N.height (M.shot i) ≤ (k.val * b : ℝ) := by
  rw [e, mul_assoc, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (h.height i b hb) (EReal.coe_nonneg.mpr t.property.le)

theorem run_eval {p} (hp : p ∈ E) (ω) (i : T.samples.Name p) :
    (M.run G t).eval ω i = G.fiber t ω (N.eval ω (M.sample i)) :=
  G.eval t ω _ (h.reg hp i)

theorem level {k : PosReal} (e : k.val = t.val * m) :
    (M.run G t).Level k :=
  fun i b hb => G.levelBudget t _ (h.mul_height t e i b hb)

theorem fired {k : PosReal} (e : k.val = t.val * m) :
    (M.run G t).Fired E r k where
  lines := by
    have f : (fun A => k.val * r A) = fun A => t.val * N.gen.rate A :=
      funext fun A => by rw [e, mul_assoc, h.rate_eq]
    rw [f]; exact G.lines t
  smooth hp i := G.sections t _ (h.reg hp i)
  sampleGaussian hp ω i := by
    rw [h.run_eval G t hp ω i]
    exact G.fiberMarginal t ω _
  shotGaussian _ := G.marginal t _
  height i b hb := (G.height t _).trans_le (h.mul_height t e i b hb)

end Sky.Screen.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections

