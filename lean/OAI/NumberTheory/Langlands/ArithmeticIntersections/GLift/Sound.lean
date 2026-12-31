module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Blue.SkyBlue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.GaussianDefs

/-!
# Properties of a Gaussian lift internal to sites

`G.Sound`: all axioms except compatibility with the arithmetic
specialization, grouping and minimization. See `GLift.Good` for
all axioms. See `Sky.Mirror` for an additional requirement for
the ordinary geometry.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith ProbabilityTheory Selection Filter

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}

class Sound (G : GLift N) : Prop where
  blue : N.Blue
  height (t) {A} (x : State N.gen A) :
    R.rowCost (G.gen t x) = ↑t.val * N.height x
  reg_iff (t) {v A} (x : State (N.loc v) A) :
    N.reg x ↔ ∃ M, ∀ᵐ ω ∂v.law, dist (v.sections.rep (G.loc t v x) ω) 0 ≤ M
  sections (t) {v A} (x : State (N.loc v) A) :
    N.reg x → v.sections.Good (G.loc t v x)
  eval (t) {v : R.Place} (ω : v.Eval) {A} (x : State (N.loc v) A) :
    N.reg x → v.sections.rep (G.loc t v x) ω = G.fiber t ω (N.eval ω x)
  squareGen : Print.Squares G.gen G.square
  squareLoc (v) : Print.Squares (fun t => G.loc t v) G.square
  squareFiber {v : R.Place} (ω : v.Eval) : Print.Squares (fun t => G.fiber t ω) G.square
  /-- Score laws use actual arithmetic units; for comparison units
  divide both scores by `√t`. -/
  pairLaw (t) {A} (x y : State N.gen A) :
    GaussianPair ((G.flag t x).toScore.pairLaw (G.flag t y))
      (t.val * dist x 0 ^ 2) (t.val * dist y 0 ^ 2) (t.val * pairing x y)
  /-- Level formula (in arithmetic units). -/
  level (t) {A} (x : State N.gen A) (hx : x ≠ 0) (s : ℝ) :
    -(G.row t A).bdl.d ((G.flag t x).ge s) =
      ↑(gaussianPDFReal 0 (t.val * dist x 0 ^ 2).toNNReal s) * (↑t.val * N.height x)
  genLaw (t) {A} (x y : State N.gen A) :
    displacement (G.gen t x) (G.gen t y) =
      gaussianReal 0 (t.val * dist x y ^ 2).toNNReal
  fiberLaw (t) {v : R.Place} (ω : v.Eval) {A} (x y : State (N.fiber ω) A) :
    displacement (G.fiber t ω x) (G.fiber t ω y) =
      gaussianReal 0 (t.val * dist x y ^ 2).toNNReal

export Sound (blue height reg_iff sections eval squareGen squareLoc squareFiber pairLaw level
  genLaw fiberLaw)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
