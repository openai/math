module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Pane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage

/-!
# Enriched stabilized system predicate

`Stage.Rich` is an output for transfer:height (purpose: show the yielded system
even has the full window structure). This says all
cells are good and all horizons admit enrichment to panes over all bins,
with finite permutation compatibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {ι : Type} [LinearOrder ι] {S : Space}

namespace Strata

/-- Candidate horizon windows for this system of slot/gauge data; including
layers, refinements and all open Jordan bins. -/
structure Enrichment (T : Stage G ι S) where
  pane (j i : ι) (h : i < j) : Pane G S
  compat {i j} (h : i < j) (g : Sym) (hg : {w : Wire | g • w ≠ w}.Finite) :
    (pane j i h).Compat (pane j i h) (S.rename g)
  rect {i j} (h : i < j) (b d) : (pane j i h b d).Rect
  pays (j : ι) {κ : Type} [Fintype κ] (i : κ → ι) (b : κ → Bin G) (d : κ → ℝ≥0)
      (hi : ∀ k, i k < j)
      (hb : Pairwise fun k l => i k = i l → Disjoint (b k).set (b l).set) :
    (T.gauge j).Pays (fun _ => 1) (fun k => pane j (i k) (hi k) (b k) (d k))
  early {i j} (h : i < j) (p : Pack) (s t : Strip G) {a : ℝ}
      (hs : s.age ≤ a) (ht : t.age ≤ a) (gs : T.good p a s.cell) (gt : T.good p a t.cell)
      (b : Bin G) {d : ℝ≥0} (hd : 0 < d) (hm : b.Early s t d) :
    (pane j i h b d).sp (T.slot p (.single i s.profile)) ≤
      (pane j i h b d).sp (T.slot p (.single j t.profile))
  late {i j} (h : i < j) (p : Pack) (s t : Strip G) {a : ℝ}
      (hs : s.age ≤ a) (ht : t.age ≤ a) (gs : T.good p a s.cell) (gt : T.good p a t.cell)
      (b : Bin G) {d : ℝ≥0} (hd : 0 < d) (hm : b.Late s t d) :
    (pane j i h b d).sp (T.slot p (.single j s.profile)) ≤
      (pane j i h b d).sp (T.slot p (.single i t.profile))

end Strata

open Strata

/-- Every cell good; all horizon windows admit full layer/refinement structure. -/
def Stage.Rich (T : Stage G ι S) : Prop :=
  (∀ p a c, T.good p a c) ∧ ∃ E : Enrichment T, ∀ i j (h : i < j) (c : Cell G) (d : ℝ≥0),
    E.pane j i h (.ofCell c) d = T.horizon j i c d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
