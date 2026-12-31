module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.LMS.Sections.Good.SectionNorm
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-!
# Section compatibility of a Gaussian lift

For regular states, the print is a good section (`G.sections`),
in particular `Good.bound_norm`, `Good.uniform_chop`,
`continuous_dist`, `continuous_gap`, see `Sections`
(and `Disintegration`, e.g. `avg_gap` in `LMS.Disintegration.Rank`).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith ProbabilityTheory

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R]
    {N : Sky K R} (G : GLift N) [G.Sound] (t : PosReal)
    {v : R.Place} {A : Lab K} {x y : State (N.loc v) A}

theorem sections_iff :
    v.sections.Good (G.loc t v x) ↔ N.reg x := by
  refine ⟨fun h => ?_, G.sections t x⟩
  obtain ⟨M,hM⟩ := h.bound_norm
  exact (G.reg_iff t x).mpr ⟨M, .of_forall hM⟩

theorem rep_loc_dist (ω : v.Eval) (hx : N.reg x) (hy : N.reg y) :
    dist (v.sections.rep (G.loc t v x) ω) (v.sections.rep (G.loc t v y) ω) ^ 2 =
      t.val * dist (N.eval ω x) (N.eval ω y) ^ 2 := by
  rw [G.eval t ω x hx, G.eval t ω y hy, (G.fiber t ω).dist_sq]

theorem rep_loc_law (ω : v.Eval) (hx : N.reg x) (hy : N.reg y) :
    displacement (v.sections.rep (G.loc t v x) ω) (v.sections.rep (G.loc t v y) ω) =
      gaussianReal 0 (t.val * dist (N.eval ω x) (N.eval ω y) ^ 2).toNNReal := by
  rw [G.eval t ω x hx, G.eval t ω y hy, G.fiberLaw]

theorem rep_loc_norm (ω : v.Eval) (hx : N.reg x) :
    dist (v.sections.rep (G.loc t v x) ω) 0 ^ 2 =
      t.val * dist (N.eval ω x) 0 ^ 2 := by
  rw [G.eval t ω x hx, (G.fiber t ω).norm_sq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
