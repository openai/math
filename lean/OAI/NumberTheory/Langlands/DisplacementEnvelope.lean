module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Transverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DepthTest.DepthPull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Spot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact

/-!
# Clean isogenies with prescribed depth bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


def _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.test {R : Arith} {v : R.Place} (e : v.Eval) :
    R.DepthTest where
  holds A C f r := (r : EReal) ≤ e.depth A C f

/-- Depth via compact window. -/
def CompactPt.test {L : T.Level} (x : L.CompactPt) : L.H.DepthTest :=
  x.eval.test.pull (L.horiz false).realize.toAddMap

/-- Loss entirely on compact orbits. -/
def Pure (u : L.H.Isogeny) : Prop :=
  L.transverse u.loss = 0

/-- Isogeny lying between prescribed depths, no transverse loss. -/
structure Envelope (u : L.H.Isogeny) (a b : L.CompactPt → ℝ) : Prop where
  pure : L.Pure u
  lower (x : L.CompactPt) : x.test.Lower u (a x)
  upper (x : L.CompactPt) : x.test.Upper u (b x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
