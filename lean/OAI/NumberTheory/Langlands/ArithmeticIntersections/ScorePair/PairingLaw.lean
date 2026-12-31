module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Pair
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Pair laws on paired scores
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

variable {L M : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {p : ScorePair L M}
    {x x' : Score L} {y y' : Score M}

open scoped RankMetric in
theorem rel.rank_ge_inf (h : p.rel x y) (h' : p.rel x' y') (s t : ℝ) :
    rk (y.ge s ⊓ y'.ge t) = p.ratio * rk (x.ge s ⊓ x'.ge t) := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  refine tendsto_nhds_unique ((continuous_rk.tendsto _).comp
    ((y.tendsto_gt_left s).comp tendsto_fst |>.inf_nhds <|
      ((y'.tendsto_gt_left t).comp tendsto_snd))) ?_
  refine (((continuous_rk.tendsto _).comp (((x.tendsto_gt_left s).comp tendsto_fst).inf_nhds
    ((x'.tendsto_gt_left t).comp tendsto_snd))).const_mul p.ratio).congr (fun a => ?_)
  exact ((h.gt a.1).rk_inf (h'.gt a.2)).symm

theorem rel.rank_ge (h : p.rel x y) (s) : rk (y.ge s) = p.ratio * rk (x.ge s) := by
  simpa only [inf_idem] using h.rank_ge_inf h s s

def scaleRatio (p : ScorePair L M) : NNReal := ⟨p.ratio, p.pos.le⟩

theorem rel.law (h : p.rel x y) : y.law = p.scaleRatio • x.law := by
  apply Score.law_unique
  refine ⟨inferInstance, fun t => ?_⟩
  rw [measureReal_nnreal_smul_apply, Score.law_real_Ici, h.rank_ge]
  rfl

theorem rel.pairLaw (h : p.rel x y) (h' : p.rel x' y') :
    y.pairLaw y' = p.scaleRatio • x.pairLaw x' := by
  apply Score.pairLaw_unique
  refine ⟨inferInstance, fun s t => ?_⟩
  rw [measureReal_nnreal_smul_apply, Score.pairLaw_real_Ici_prod_Ici, h.rank_ge_inf h']
  rfl

theorem rel.mean (h : p.rel x y) : y.mean = p.ratio * x.mean := by
  rw [Score.mean, h.law, integral_smul_nnreal_measure]
  rfl

theorem rel.pair (h : p.rel x y) (h' : p.rel x' y') :
    y.pair y' = p.ratio * x.pair x' := by
  rw [Score.pair, h.pairLaw h', integral_smul_nnreal_measure]
  rfl

theorem rel.d2 (h : p.rel x y) (h' : p.rel x' y') :
    y.d2 y' = Real.sqrt p.ratio * x.d2 x' := by
  rw [Score.d2, Score.d2, h.pairLaw h', integral_smul_nnreal_measure]
  exact Real.sqrt_mul p.pos.le _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair
