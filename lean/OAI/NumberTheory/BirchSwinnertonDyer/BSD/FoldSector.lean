module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.FoldPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankApproxSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost

/-!
# Sector and nuclear series hypotheses

Connections to the potential construction.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Bound BSD.P3.Paired BSD.P3.Vol BSD.P3.Jensen

namespace BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]

theorem StrongEntire.nSeries [ShrinkRank C] {X Y : Entire C} {f : X ⟶ Y}
    {D : RankDeck Y.base} (hf : StrongEntire D f.series) : NSeries f := by
  obtain ⟨q,hq⟩ := hf.zero.soft.bound
  refine ⟨q,fun n t ht => ?_⟩
  specialize hq n t ht
  rw [zero_sub,abs_of_nonneg (ell_nonneg _)] at hq
  refine hq.trans (ENNReal.ofReal_le_ofReal (q.mono (add_le_add ?_ le_rfl)))
  simpa using ell_le n

variable [Linear ℂ C] [CostLinear ℂ C]
  {X : ℤ → Entire C} {f : ∀ n, X n ⟶ X n} {b : ℝ}

theorem Soft.sector (hb : 0 < b)
    (hf : Soft (fun i : ℤ × ℂ => ell ‖i.2‖) (fun i => Course b i.2 - |(i.1:ℝ)|)
      (fun i => (Entire.eval i.2).map (f i.1) - 𝟙 _))
    (hn : ∀ n, NSeries (f n - 𝟙 _)) : Sector f where
  nuc := hn
  growth := hf.course_growth hb.le
  decay := by
    obtain ⟨K,hK,h⟩ := hf.course_decay hb
    exact ⟨0,K,hK,fun z hz t ht => by rw [zero_add]; exact h z hz t ht⟩

end BSD.P3.Vol

namespace BSD.P4.Fold
variable {P : Probe} [P.Saturated] [ShrinkRank (Ban ℂ P)]
  {Q : Pair (Entire (Ban ℂ P)) ℤ}
  {D : DeckPile (baseSeq Q.R)}

namespace LaneRapid

theorem lane_nSeries (h : LaneRapid Q D) (t : Tag) (n : ℤ) :
    NSeries ((Q.blocks - Blocks.basic _).get t n) :=
  ((h t).strong n).nSeries

theorem fold_nSeries (h : LaneRapid Q D) (t : Tag) (i : ZMod 2) :
    NSeries (((foldPair Q).blocks - Blocks.basic _).get t i) :=
  (h.fold_strong t i).nSeries

theorem jointCost_fold (h : LaneRapid Q D) (z : ℂ) (t : ℝ) :
    jointCost (foldPair Q).blocks.p z t = jointCost Q.blocks.p z t := by
  have e := (h.pivot_eval z).sub (Step.id _)
  refine Eq.trans (tsum_congr fun i => ?_) (ENNReal.tsum_fiberwise _
    (fun n : ℤ => (n : ZMod 2)))
  exact Ban.ocost_diagonal
    (fun n : Slice i => (Entire.eval z).map (Q.blocks.p n) - 𝟙 _)
    ((Entire.eval z).map ((foldPair Q).blocks.p i) - 𝟙 _)
    (fun n => e.comm _ _ n.2) (-t)

theorem sector_fold (h : LaneRapid Q D) (hs : Sector Q.blocks.p) :
    Sector (foldPair Q).blocks.p where
  nuc := h.fold_nSeries .p
  growth := by
    obtain ⟨q,hq⟩ := hs.growth
    exact ⟨q, fun z t ht => by rw [h.jointCost_fold]; exact hq z t ht⟩
  decay := by
    obtain ⟨x,K,hK,d⟩ := hs.decay
    exact ⟨x,K,hK, fun z hz t ht => by rw [h.jointCost_fold]; exact d z hz t ht⟩

end LaneRapid
end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
