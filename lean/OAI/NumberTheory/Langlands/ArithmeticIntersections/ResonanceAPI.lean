module

public import OAI.NumberTheory.Langlands.Resonant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Resonant projection

`P.Resonant` passes to projections along paired kernels of quotient maps
of neutrals. Hypotheses on the second kernel can be produced by
pairing with such a first kernel: clearance transfers, so one may then
take a saturated quotient.

The projection is expressed via **generic** arrows, to give exactly
the same projected pairing across levels.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open RankProjection (ofEpic)

/-- Projection results gate. -/
class ResonanceTheory : Prop where
  clear {R : Arith} [Arith.Coherent R] [Arith.Complete R]
      {K : GField} {A : Palette R K} {w : FinPlace K → ℝ}
      {S : AR w} {X X' : S.C} {Y : R.Bundle}
      {P : ScorePair (Sb (S.gen X)) Y.Cut} (h : P.Resonant S X A Y)
      (hS : S.Flat)
      {p : Mor (S.gen X) (S.gen X')}
      (hp : p.Epic)
      (ip : ∃ f : Mor X X', S.gen.map f = p)
      {v} (hv : P.cut p.ker v) :
      Y.Clear v
  project {R : Arith} [Arith.Coherent R] [Arith.Complete R]
      {K : GField} {A : Palette R K} {w : FinPlace K → ℝ}
      {S : AR w} {X X' : S.C} {Y Y' : R.Bundle}
      {P : ScorePair (Sb (S.gen X)) Y.Cut} (h : P.Resonant S X A Y)
      (hS : S.Flat) (hs : ∀ v, (A.spec v).Good)
      (hY : Y.Neutral) (hY' : Y'.Neutral)
      {p : Mor (S.gen X) (S.gen X')} {q : Mor Y.gen Y'.gen}
      (hp : p.Epic) (hq : q.Epic)
      (ip : ∃ f : Mor X X', S.gen.map f = p)
      (iq : ∃ g : Mor Y.obj Y'.obj, g.Epic ∧ Y.map Y' g = q)
      (ker : P.cut p.ker q.ker) :
      (P.project (ofEpic hp) (ofEpic hq) (ker.ofEpic hp hq)).Resonant S X' A Y'

alias ScorePair.Resonant.clear := ResonanceTheory.clear
alias ScorePair.Resonant.project := ResonanceTheory.project

end OAI.NumberTheory.Langlands.ArithmeticIntersections
