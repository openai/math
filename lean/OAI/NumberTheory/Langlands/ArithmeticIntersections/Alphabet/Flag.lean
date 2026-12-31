module

public import OAI.NumberTheory.Langlands.Score2.ScoreBT
public import OAI.NumberTheory.Langlands.RankedGrid
public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.TensorSbBasic

import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.Geometry.Langlands.RelativeDisplacement
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Spelling out score geometry

Total units. Compare P1 `amb:flags`, `amb:flagmetric`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Alphabet

open Geometry.Langlands

open MeasureTheory Set _root_.Filter _root_.Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- The flags are exactly the decreasing left-continuous families
with limiting extremes. -/
theorem represents_flag [MetricSpace L] [RankMetric L] (x : ℝ → L) :
    (∃ F : Score L, F.ge = x) ↔
    (Antitone x ∧ (∀ t, Tendsto x (𝓝[<] t) (𝓝 (x t))) ∧
      Tendsto x atBot (𝓝 ⊤) ∧ Tendsto x atTop (𝓝 ⊥)) := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.ge_antitone, F.tendsto_ge_left, F.tendsto_ge_atBot, F.tendsto_ge_atTop⟩
  · rintro ⟨h, l, b, t⟩
    exact ⟨Score.ofLimits x h l b t, rfl⟩

/-- Score law and pair law. -/
theorem flag_laws (F G : Score L) :
    IsFiniteMeasure F.law ∧ (∀ a, F.law.real (Ici a) = rk (F.ge a)) ∧
    IsFiniteMeasure (F.pairLaw G) ∧
    (∀ a b, (F.pairLaw G).real (Ici a ×ˢ Ici b) = rk (F.ge a ⊓ G.ge b)) ∧
    (F.pairLaw G).real univ = rk (⊤ : L) ∧
    (F.pairLaw G).map Prod.fst = F.law ∧
    (F.pairLaw G).map Prod.snd = G.law := by
  refine ⟨inferInstance, F.law_real_Ici, inferInstance, F.pairLaw_real_Ici_prod_Ici G,
    F.pairLaw_real_univ G, ?_⟩
  rw [← Score.law_pairGrid]
  exact ⟨(F.realizes_fst G).law.symm, (F.realizes_snd G).law.symm⟩

/-- Link the CAT/BT operations and the manuscript's integrals,
including integrability. -/
theorem flag_metric (F G : Score2 L) :
    let π := F.pairLaw G
    (Integrable (fun s => s) F.law ∧ rk F = ∫ s, s ∂(F.law)) ∧
    (Integrable (fun p => |p.1 - p.2|) π ∧ rdist F G = ∫ p, |p.1 - p.2| ∂π) ∧
    (Integrable (fun p => (p.1 - p.2) ^ 2) π ∧ dist F G ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂π) ∧
    (Integrable (fun p => p.1 * p.2) π ∧ pairing F G = ∫ p, p.1 * p.2 ∂π) ∧
    displacement G F = π.map (fun p => p.1 - p.2) := by
  have hd : displacement G F = F.diffLaw G := by
    refine displacement_eq _ _ (Score.integrable_diffLaw F.l2.l1 G.l2.l1) fun t => ?_
    rw [Score.callPayoff_diffLaw F.l2.l1 G.l2.l1, gap_eq]
    rfl
  have h1 : rdist F G = F.d1 G := by
    rw [rdist_comm, ← integral_abs_displacement, hd, Score.d1_eq_diffLaw]
  have h2 := Score.d2_sq_eq_integral (F : Score L) G
  have f := F.toScore.realizes_fst G
  have g := F.toScore.realizes_snd G
  refine ⟨⟨F.l2.l1, rfl⟩, ⟨?_, h1⟩, ⟨?_, h2⟩, ⟨?_, F.pairing_eq G⟩, hd⟩
  all_goals rw [← Score.law_pairGrid]
  · exact ((f.integrable F.l2.l1).sub (g.integrable G.l2.l1)).abs
  · exact ((f.memLp F.l2).sub (g.memLp G.l2)).integrable_sq
  · exact f.integrable_mul g F.l2 G.l2

/-- Geometry on the space of all L² flags. -/
theorem flag_cone (L : Type*) [CompleteLattice L] [Ranked L] [CutOK L] :
    CompleteSpace (Score2 L) ∧ CAT0Cone (Score2 L) :=
  ⟨inferInstance, inferInstance⟩

/-- The interpolant in the grid of the two flag variables. -/
theorem flag_interp (F G : Score2 L) :
    ∃ D : Grid (ℝ × ℝ) L, D.law = F.pairLaw G ∧
      (∀ t, D.cut {p | t ≤ p.1} = F.ge t) ∧
      (∀ t, D.cut {p | t ≤ p.2} = G.ge t) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, D.cut {p | t ≤ (1 - u) * p.1 + u * p.2} =
        (interp F G u).ge t := by
  have f := F.toScore.realizes_fst G
  have g := F.toScore.realizes_snd G
  refine ⟨F.pairGrid G, Score.law_pairGrid .., f.cut_ge, g.cut_ge, fun u hu t => ?_⟩
  rw [F.interp_eq G hu.1 hu.2]
  exact ((f.scale (sub_nonneg.mpr hu.2)).add (g.scale hu.1)).cut_ge t

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [LengthComplete C]

/-- Tensor score on the external grid — both strict and inclusive,
rectangles and rectangular cylinders. -/
theorem flag_tensor {X Y : C} (F : Score (Sb X)) (G : Score (Sb Y)) :
    ∃ D : Grid (ℝ × ℝ) (Sb (X ⊗ₒ Y)), D.law = F.law.prod G.law ∧
      (∀ s t, D.cut (Ici s ×ˢ Ici t) = (F.ge s).tensor (G.ge t)) ∧
      (∀ s, D.cut (Ici s ×ˢ univ) = (F.ge s).tensor (⊤ : Sb Y)) ∧
      (∀ t, D.cut (univ ×ˢ Ici t) = (⊤ : Sb X).tensor (G.ge t)) ∧
      (∀ t, D.cut {p | t ≤ p.1 + p.2} = (F.tensor G).ge t) ∧
      (∀ t, D.cut {p | t < p.1 + p.2} = (F.tensor G).gt t) := by
  have h := F.realizes.tensor (Sb.pair X Y) G.realizes
  refine ⟨_, (Sb.pair X Y).law_tensorGrid F.grid G.grid, ?_, ?_, ?_, h.cut_ge, h.cut_gt⟩
  · intro s t
    rw [IndepPair.cut_tensorGrid_prod _ _ _ (.Ici _) (.Ici _), F.cut_grid_Ici, G.cut_grid_Ici,
      Sb.rect_eq_tensor]
  · intro s
    rw [IndepPair.cut_tensorGrid_prod _ _ _ (.Ici _) .univ, F.cut_grid_Ici, Grid.cut_univ,
      Sb.rect_eq_tensor]
  · intro t
    rw [IndepPair.cut_tensorGrid_prod _ _ _ .univ (.Ici _), Grid.cut_univ, G.cut_grid_Ici,
      Sb.rect_eq_tensor]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Alphabet
