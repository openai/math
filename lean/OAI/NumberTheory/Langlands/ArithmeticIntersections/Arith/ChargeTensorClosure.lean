module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Charge tensor law from ambientness

Encode each list of charges by an ordinary finite tilt (binary scores,
plus one scalar). Pair up one-sided scores with zero on the opposite
factor. This yields the convolution law simultaneously for independent
charges on both factors, combined cylindrically.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory
open scoped NNReal Ac

section Reps
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

private def steps (J : CutTilt L) : List (Score L) :=
  J.map fun p => (Score.ind p.2).scale p.1

private def reps (J : CutTilt L) : List (Score L) :=
  Score.constant (-J.weightSum) :: steps J

private lemma finite_reps (J : CutTilt L) : ∀ F ∈ reps J, F.FiniteStep := by
  intro F h
  rcases List.mem_cons.mp h with rfl | h
  · exact Score.finiteStep_constant _
  obtain ⟨⟨v, x⟩, _, rfl⟩ := List.mem_map.mp h
  change ((Score.ind x).scale v).FiniteStep
  rcases le_or_gt (v:ℝ) 0 with hv | hv
  · rw [Score.scale_neg_or_zero _ hv]
    exact Score.finiteStep_constant 0
  · apply Set.Finite.subset (Score.finiteStep_ind x)
    rintro _ ⟨t, rfl⟩
    rw [Score.ge_scale _ hv]
    exact Set.mem_range_self _

variable [Ranked L] [CutOK L] [Ranked M] [CutOK M]

private lemma sum_reps (J : CutTilt L) :
    ((reps J).map Score.degree).sum = J.charges := by
  have h : ((steps J).map Score.degree).sum = J.degree := by
    induction J with
    | nil => simp [steps]
    | cons p J ih =>
      change (((Score.ind p.2).scale p.1 :: steps J).map Score.degree).sum = _
      rw [List.map_cons, List.sum_cons, ih, CutTilt.degree_cons,
        Score.degree_scale (Score.bounded_ind _).l2.l1, Score.degree_ind]
  rw [reps, List.map_cons, List.sum_cons, h, Score.degree_constant, CutTilt.charges, add_comm]

private lemma map_reps (J : CutTilt L) (f : RankHom L M) :
    (reps J).map f.mapScore = reps (J.refMap f) := by
  rw [reps, reps, CutTilt.weightSum_refMap]
  simp only [List.map_cons, RankHom.mapScore_constant,
    steps, CutTilt.refMap, List.map_map, Function.comp_def,
    RankHom.mapScore_scale, RankHom.mapScore_ind]

end Reps

section Lists

variable {R : Arith} [Coherent R] {P Q : R.G}

private lemma score_left (F : Score (Sb P)) :
    TensorScore F 0 ((Sb.pair P Q).leftHom.mapScore F) := by
  intro t
  refine le_antisymm (iSup₂_le fun a ha => ?_) (iSup_le fun a => iSup₂_le fun b ht => ?_)
  · apply le_iSup_of_le a
    apply le_iSup₂_of_le 0 (by rwa [add_zero])
    rw [Score.zero_def, Score.ge_constant, ite_eq_left le_rfl, Sb.tensor_top]
    exact le_rfl
  · rw [Score.zero_def, Score.ge_constant]
    split
    · rename_i hb
      rw [Sb.tensor_top]
      exact ((Sb.pair P Q).leftHom.mapScore F).ge_le_gt
        (ht.trans_le (add_le_of_nonpos_right hb))
    · rw [Sb.tensor_bot]; exact bot_le

private lemma score_right (F : Score (Sb Q)) :
    TensorScore 0 F ((Sb.pair P Q).rightHom.mapScore F) := by
  intro t
  refine le_antisymm (iSup₂_le fun b hb => ?_) (iSup_le fun a => iSup₂_le fun b ht => ?_)
  · apply le_iSup_of_le 0
    apply le_iSup₂_of_le b (by rwa [zero_add])
    rw [Score.zero_def, Score.ge_constant, ite_eq_left le_rfl, Sb.top_tensor]
    exact le_rfl
  · rw [Score.zero_def, Score.ge_constant]
    split
    · rename_i ha
      rw [Sb.top_tensor]
      exact ((Sb.pair P Q).rightHom.mapScore F).ge_le_gt
        (ht.trans_le (add_le_of_nonpos_left ha))
    · rw [Sb.bot_tensor]; exact bot_le

private lemma combined (fs : List (Score (Sb P))) (gs : List (Score (Sb Q))) :
    TensorList (fs ++ List.replicate gs.length 0) (List.replicate fs.length 0 ++ gs)
      (fs.map (Sb.pair P Q).leftHom.mapScore ++ gs.map (Sb.pair P Q).rightHom.mapScore) := by
  induction fs with
  | cons F fs ih => exact .cons (score_left F) ih
  | nil =>
    induction gs with
    | nil => exact .nil
    | cons G gs ih => exact .cons (score_right G) ih

private lemma finite_zero (n : ℕ) :
    ∀ F ∈ (List.replicate n (0 : Score (Sb P))), F.FiniteStep := by
  intro F h
  rw [(List.mem_replicate.mp h).2]
  exact Score.finiteStep_constant 0

private lemma sum_zero (n : ℕ) :
    ((List.replicate n (0 : Score (Sb P))).map Score.degree).sum = 0 := by
  simp

end Lists

public theorem ChargeTensorAPI.proved : ChargeTensorAPI where
  convolution {R} _ A B J K := by
    have h := Ambient.tiltConvolution A B (combined (reps J) (reps K))
      (fun _ h => (List.mem_append.mp h).elim (finite_reps J _) (finite_zero _ _))
      (fun _ h => (List.mem_append.mp h).elim (finite_zero _ _) (finite_reps K _))
    rw [map_reps, map_reps] at h
    simp only [Bundle.tilt, List.map_append, List.sum_append, sum_reps, sum_zero,
      add_zero, zero_add] at h
    rw [add_assoc]
    exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
