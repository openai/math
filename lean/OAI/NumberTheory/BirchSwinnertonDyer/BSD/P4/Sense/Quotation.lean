module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Bias
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Interpret
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Minor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Caps

/-!
# Euler lengths on sensor sheaves

This file: interface. For leg or pin roots and duration-bounded-above
branches; the graph on **remaining** axes should be acyclic. The twist
itself needs no width hypothesis. Uses the SlotStat convention of P2.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose]
public section
noncomputable section

namespace BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Fintype I] [LinearOrder I] (S : Sense R p I)

open LegTwist


/-- Mask of cuts for which Euler lengths are quoted. The arguments
are the list of cuts, remaining axes, and multiplicity. -/
inductive Pruning : List (Cut (STw p I)) → Finset I → ℝ → Prop where
  | nil : Pruning [] Finset.univ 1
  | pin {ps s c i} (h : Pruning ps s c) (hi : i ∈ s) (q : Cut (RefinedPole p)) :
      Pruning (pinCut i q :: ps) (s.erase i) (c * mass q.val)
  | leg {ps s c i} (h : Pruning ps s c) (hi : i ∈ s) (q : Cut Leg) :
      Pruning (legCut i q :: ps) (s.erase i) (c * Leg.charge q.val)
  | seam {ps s c i j} (h : Pruning ps s c) (hi : i ∈ s) (hj : j ∉ s)
      (q : Cut Seam) (hc : q.val.Capped) :
      Pruning (edgeCut i j q :: ps) (s.erase i) (c * mass q.val)
  | perm {ps qs s c} (h : Pruning ps s c) (e : ps.Perm qs) : Pruning qs s c

/-- RR matrix with insertion weights and leg charges on the diagonal. -/
def meanMatrix (x : Wrd I) (D : STw p I) : Matrix I I ℝ :=
  D.twist.rrMatrix + Matrix.diagonal (x.bias (Letter.mean p) D.leg)

variable (L : LocalLen (Obj S.P))

abbrev stats (x : Wrd I) : SlotStat (STw p I) := L.slotStat (RΓ (S.X x))

/-- Price claim for a word. -/
structure Quoted (d : ℝ) (x : Wrd I) : Prop where
  works : L.WorksOn (RΓ (S.X x))
  isLES : (S.stats L x).IsLES
  rr {ps s c} (h : Pruning ps s c)
      {D : STw p I} (hd : (D.twist.graph.induce s).IsAcyclic) :
    (S.stats L x).euler ps D =
      d / R.b ^ Fintype.card I * Fintype.card x.ι * c * principalDet (meanMatrix x D) s

end BSD.P4.Sense

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
