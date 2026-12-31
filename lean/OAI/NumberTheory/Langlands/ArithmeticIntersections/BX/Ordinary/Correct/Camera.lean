module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Ord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Models

/-! # Ordinary digit maps, Gaussian displacement at evaluations -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Correct
open EN Arith ProbabilityTheory

variable {B : Base} {T : PlaceTower} {C : GField → ℝ} {o : OrdFrame}
  [HaveSun] [Full B.R] [Digit.API]
  {X : Ordinary B T C o} (h : X.Correct)
  {p : Nat.Primes} {v : B.R.Place} (hv : v.SectorOf (B.prime p))
include h hv

theorem model : (X.screen.ordModel p v).Valid 1 := by
  let := h.lift
  let := X.lift.blue
  exact h.screen.ordModel (Set.mem_univ _) hv

theorem modelAt (e : v.Eval) : (X.screen.ordModelAt p e).Valid 1 := by
  let := h.lift
  let := X.lift.blue
  exact h.screen.ordModelAt (Set.mem_univ _) hv e

variable (D : o.replica)
omit [Digit.API] in
theorem regular (U) : X.sky.reg ((X.screen.ordModel p v).read D U) := by
  let := h.lift
  let := X.lift.blue
  exact h.screen.reg_ordModel (Set.mem_univ _) hv D U

variable [∀ i, Digit.PPower p (D.seq i)] (t : PosReal)

/-- At **each** evaluation, in arithmetic units. -/
theorem model_law (e : v.Eval) {U V}
    (hU : (o.digit p D).valid U) (hV : (o.digit p D).valid V) :
    displacement
        (v.sections.rep (X.lift.loc t v ((X.screen.ordModel p v).read D U)) e)
        (v.sections.rep (X.lift.loc t v ((X.screen.ordModel p v).read D V)) e) =
      gaussianReal 0 (t.val * (o.digit p D).dSq U V).toNNReal := by
  let := h.lift
  rw [X.lift.eval _ _ _ (h.regular hv D U), X.lift.eval _ _ _ (h.regular hv D V),
    X.screen.eval_ordModel, X.screen.eval_ordModel,
    X.lift.fiberLaw, ((h.modelAt hv e).laws D).dSq hU hV,one_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Correct
