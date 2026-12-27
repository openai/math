module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HdrPlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack

/-!
# Pair test data

For `q : Layout C b`, `X Y : q.Slot` (VP over AQ at the spur supports),
`V : Primary`, proposed native rows `j : q.Cue V X Y`.
The test asks for an isomorphism `e : q.PairIso V X Y` at all
bead trials, such that in each finite fiber the jet rows match:
`q.Pass V X Y j e`.

`HdrTest`: passing implies `q.HdrPlot V X Y j`.
Also transports other compatible rows.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout
open _root_.CategoryTheory CategoryTheory Log Pack

variable {C : Context} {I : Type} {b : Budget I} (q : Layout C b)

abbrev trialS :=
  ((alignS C).rational.atPools q.pool q.light).loc.vp

abbrev trialD (V : Primary) :=
  ((alignD C V).rational.atPools q.pool q.light).loc.vp

local notation "M" => C.R.paletteAQ.live

theorem trialCross (a : I × ℕ) :
    Cross (M (q.spur a.1)) (M ((q.pool a.1).trialSet a.2))
      (M (q.spur a.1 ∪ (q.pool a.1).trialSet a.2)) :=
  ((armedRational C).side _ _ q.disjoint).loc a

abbrev leftTrial (Y : q.Slot) :=
  (VP.tensor q.trialCross).obj ((VP.reindex Prod.fst).obj Y) q.trialS

abbrev rightTrial (V : Primary) (X : q.Slot) :=
  (VP.tensor q.trialCross).obj ((VP.reindex Prod.fst).obj X) (q.trialD V)

variable (V : Primary) (X Y : q.Slot)

abbrev PairIso :=
  q.leftTrial Y ≅ q.rightTrial V X

/-- The pair test. -/
structure Pass (j : q.Cue V X Y) (e : q.PairIso V X Y) : Prop where
  row i p u : (j i p u).over ((C.R.paletteFPlus p).live (q.spur i))
  square i n p u :
    mkron ((X.raw i).toFinite p).proj ((((q.pool i).trial n).jetD V p).row u).matrix *
      ((e.hom.raw (i,n)).matrix.map (C.R.af p)) =
    mkron (j i p u).matrix (((q.pool i).trial n).S.finite p).proj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout
