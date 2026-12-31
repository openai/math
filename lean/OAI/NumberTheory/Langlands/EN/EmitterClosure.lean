module

public import OAI.NumberTheory.Langlands.EN.Scene
public import OAI.NumberTheory.Langlands.EN.EmitterHeat
import OAI.NumberTheory.Langlands.FlagTransfer
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EN.Speed
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.EN.ErrorProof
import OAI.NumberTheory.Langlands.EN.SceneProof
import OAI.NumberTheory.Langlands.EN.HeatProof

/-!
# Closure: emitter structure

Closure for EN single-place theory.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

/-- Bounded emitter grading and order estimates. The four emission
clauses come directly from the source and target grade tests
(flag transfer). -/
theorem emCoreTheorem : EmCoreTheorem where
  core G := {
    cap := fun f x => ⟨x.capped.quot f, x.capped.ker f⟩
    quot_arrow := fun f x => (f.target_quot (.id _) x.capped x.capped).emit x.emits
    ker_arrow := fun f x => (f.source_ker (.id _) x.capped x.capped).emit x.emits
    quot_test := fun f x => (f.source_quot _ _ _ _).emit
    ker_test := fun f x => (f.target_ker _ _ _).emit
    grade_tens := grade_tens
    lon_grade := fun f x => f.lon_grades _
    dist_grade := fun f x y => f.dist_sq_grades _ _
    ordered_sq := by
      intro A x y s hs h k
      rw [dist_comm]
      refine Emits.dist_sq_le (Em.le_def.mp h) hs ?_ x.isEven
      have g := (Em.translate_le_translate (-s)).mpr k
      rw [Em.translate_translate, add_neg_cancel, Em.translate_zero] at g
      exact g
    translate_le := fun x _ _ h => Emit.mono x.emits h
  }

theorem emMetricTheorem : EmMetricTheorem :=
  letI := emCoreTheorem
  emMetricProof

theorem emErrorTheorem : EmErrorTheorem :=
  letI := emMetricTheorem
  emErrorProof

theorem emSceneTheorem : EmSceneTheorem :=
  letI := emErrorTheorem
  emSceneProof

theorem emPaddingTheorem : EmPaddingTheorem :=
  letI := emErrorTheorem
  emPaddingProof

theorem emHeatTheorem : EmHeatTheorem :=
  letI := emPaddingTheorem
  emHeatProof

end OAI.NumberTheory.Langlands.EN
