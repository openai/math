module

public import OAI.NumberTheory.Langlands.Score2.ScoreBT
public import OAI.NumberTheory.Langlands.RankedMoments
public import OAI.Probability.Langlands.ProbabilityDefs
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-! Pair formulas used by the tangent law. -/

noncomputable section

namespace OAI.Geometry.Langlands.LogFormulas

open NumberTheory.Langlands Probability.Langlands

open _root_.MeasureTheory

variable {R : Type*} [CompleteLattice R] [Ranked R] [CutOK R]
variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {D : Grid Ω R}
  {F G : Score2 R} {f g : Ω → ℝ}

public theorem realized (F G : Score2 R)
    (hf : D.Realizes F.toScore f) (hg : D.Realizes G.toScore g) :
    gap F G = ∫ w, max (f w - g w) 0 ∂D.law := by
  rw [gap, Score2.rk_eq, Score2.rk_eq, Score2.toScore_inf, hf.mean, (hf.inf hg).mean,
    ← integral_sub (g := fun w => min (f w) (g w)) (hf.integrable F.l2.l1)
      ((hf.integrable F.l2.l1).inf (hg.integrable G.l2.l1))]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change f w - min (f w) (g w) = max (f w - g w) 0
  rcases le_total (f w) (g w) with h|h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

public theorem call (F G : Score2 R)
    (hf : D.Realizes F.toScore f) (hg : D.Realizes G.toScore g) (s : ℝ) :
    callPayoff (D.law.map (fun w => f w - g w)) s = gap F (shift G s) := by
  rw [callPayoff_map (X := fun w => f w - g w) (hf.meas.sub hg.meas).aemeasurable,
    realized _ _ hf (hg.addConst s)]
  simp_rw [sub_add_eq_sub_sub]

public theorem pair_gap (F G : Score2 R) :
    ∫ z, max (z.1-z.2) 0 ∂(F.pairLaw G.toScore) = gap F G := by
  rw [← Score.law_pairGrid]
  exact (realized F G (F.realizes_fst G.toScore) (F.realizes_snd G.toScore)).symm

public theorem pair_inf (F G : Score2 R) :
    ∫ z, max (min z.1 z.2) 0 ∂(F.pairLaw G.toScore) = gap (F ⊓ G) 0 := by
  rw [← Score.law_pairGrid, realized _ _
    ((F.realizes_fst G.toScore).inf (F.realizes_snd G.toScore)) (Grid.realizes_zero _)]
  simp_rw [sub_zero]

public theorem pair_sup (F G : Score2 R) :
    ∫ z, max (min (-z.1) (-z.2)) 0 ∂(F.pairLaw G.toScore) = gap 0 (F ⊔ G) := by
  rw [← Score.law_pairGrid, realized _ _ (Grid.realizes_zero _)
    ((F.realizes_fst G.toScore).sup (F.realizes_snd G.toScore))]
  have h (x y : ℝ) : -max x y = min (-x) (-y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
    · rw [max_eq_left h, min_eq_left (neg_le_neg h)]
  simp_rw [zero_sub, h]

public theorem gap_scale (F G : Score2 R) {t : ℝ} (ht : 0 ≤ t) :
    gap (F.scale t) (G.scale t) = t * gap F G := by
  have hf := F.realizes_fst G.toScore
  have hg := F.realizes_snd G.toScore
  rw [realized _ _ (hf.scale ht) (hg.scale ht), realized _ _ hf hg,
    ← integral_const_mul]
  simp_rw [mul_max_of_nonneg _ _ ht, mul_sub, mul_zero]

public theorem gap_origin (F : Score2 R) :
    gap F 0 = callPayoff F.law 0 := by
  rw [realized _ _ (Score.realizes _) (Grid.realizes_zero _), Score.law_grid, callPayoff]

end OAI.Geometry.Langlands.LogFormulas
