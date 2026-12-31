module

public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Step.Stage.StepPay
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Equivalence between cut and score descriptions of finite tilts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace CutTilt

universe u v

variable {X : Type u} {Y : Type*} [CompleteLattice X] [CompleteLattice Y]
variable (J : CutTilt X)

def scores : List (Score X) := J.map (fun p => (Score.ind p.2).scale p.1)

theorem scores_finite : ∀ F ∈ J.scores, F.FiniteStep := by
  intro F h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact (Score.finiteStep_ind _).scale _

variable [Ranked X] [CutOK X] [Ranked Y] [CutOK Y]

theorem sum_scores : (J.scores.map Score.degree).sum = J.degree := by
  simp only [scores, degree, List.map_map, Function.comp_def,
    Score.degree_scale (Score.bounded_ind _).l2.l1, Score.degree_ind]

theorem map_scores (f : RankHom X Y) : J.scores.map f.mapScore = (J.refMap f).scores := by
  simp only [scores, refMap, List.map_map, Function.comp_def, RankHom.mapScore_scale,
    RankHom.mapScore_ind]

open ArithmeticIntersections.Arith.Step

/-- A sum of finite-step score degrees is a cut tilt plus a scalar. The same
description works after mapping all levels and references by a rank hom. -/
theorem expand_scores {fs : List (Score X)} (h : ∀ F ∈ fs, F.FiniteStep) :
    ∃ (J : CutTilt X) (c : ℝ),
      ∀ {Y : Type v} [CompleteLattice Y] [Ranked Y] [CutOK Y] (f : RankHom X Y),
        ((fs.map f.mapScore).map Score.degree).sum =
        (J.refMap f).degree + Degree.flat c := by

  let s : Stage X := ⟨fun _ => True,trivial,trivial,fun _ _ => trivial,fun _ _ => trivial⟩
  let gs : List s.Flag := fs.attach.map fun p => ⟨p.val,h _ p.2,fun _ => trivial⟩
  have e : gs.map Subtype.val = fs := by simp [gs, Function.comp_def]
  obtain ⟨K,c,k⟩ := Stage.pay gs
  let J : CutTilt X := K.map fun p => (p.1,p.2.val)
  refine ⟨J, -c, ?_⟩
  intro Y _ _ _ f
  let g := f.toCompleteLatticeHom
  have m : fs.map f.mapScore = Stage.send gs g := by
    rw [← e,List.map_map]; rfl
  rw [m]
  ext y
  have q : Stage.bonus K g y = (J.refMap f).bonus y := by
    simp only [Stage.bonus, J, refMap, bonus, List.map_map, Function.comp_def, inf_comm y]
    rfl
  rw [k, Degree.add_apply, Degree.flat_apply, degree_apply, q, ← EReal.coe_add, neg_mul,
    sub_eq_add_neg]

end CutTilt
end OAI.NumberTheory.Langlands
