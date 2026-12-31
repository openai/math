module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rich
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Field
import OAI.NumberTheory.Langlands.ArrayCost

/-!
# Obtaining an enrichment, through-match on the original good cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space}
  {ι : Type} [LinearOrder ι] {T : Stage G ι S} {I : Type}
open Filter Topology

private theorem Sheet.inc {R : Run G I} {L : Cell G → Layer S} (A : Sheet R L)
    (b : Bin G) (d) {a} (p q : S.pred a)
    (h : ∀ k, ((R.s k).mix L b d).sp p ≤ ((R.s k).mix L b d).sp q) :
    (A.pane b d).sp p ≤ (A.pane b d).sp q := by
  change (A.layer b d).sp p ≤ (A.layer b d).sp q
  rw [(A.lim b).sp, (A.lim b).sp]
  exact (A.rank b d).cls_le (.of_forall h)

theorem Source.enrich_of_run [RankQuotients.{0}] (Q : Source T) (R : Run G I) :
    Nonempty (Enrichment T) := by
  let A {i j} (h : i < j) : Sheet R (Q.layer h) := Classical.choice <|
    Sheet.exists R (Q.layer h) fun c d => (Q.same h c d).scale.trans (T.scale h c d.coe_nonneg)
  exact ⟨{
    pane _ _ h := (A h).pane
    compat h := (A h).compat
    early h p u v _ hu hv gu gv b d hd hm :=
      (A h).inc b d _ _ (fun _ => Q.early _ h p u v hu hv gu gv b hd hm)
    late h p u v _ hu hv gu gv b d hd hm :=
      (A h).inc b d _ _ (fun _ => Q.late _ h p u v hu hv gu gv b hd hm)
    rect h b d := by
      intro x y p q hpq
      rw [← RankPP.Window.bonus_zero_iff_rect]
      refine tendsto_nhds_unique_of_eventuallyEq
        (((A h).lim b).tendsto_bonus d (S.cols y p) (S.rows x q))
        tendsto_const_nhds (.of_forall fun k => ?_)
      exact (RankPP.Window.bonus_zero_iff_rect _ _ _).mpr (Q.rect (R.s k) h b d p q hpq)
    pays j _ _ i b d hi hb := by
      intro x p q
      refine le_of_tendsto_of_tendsto ?_ (tendsto_const_nhds (f := R.U.f))
        (.of_forall fun k => Q.pays (R.s k) j i b d hi hb p q)
      exact tendsto_const_nhds.add (ENNReal.tendsto_ofReal
        (tendsto_finsetSum _ (fun k _ => tendsto_const_nhds.mul
          (((A (hi k)).lim (b k)).tendsto_bonus (d k) p q))))
  }⟩

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
