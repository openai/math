import OAI.RepresentationTheory.Algebraic.TensorWords
import OAI.RepresentationTheory.Graded.SemidirectProduct

/-!
Reductive actions on the coordinates of phase-decorated tensor words.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetRealization
open OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2

lemma phased_coordinates : wordCoordinates .lifted = coord True := congrArg coord (eq_true rfl)

variable {N : Type} [Group N] {R : RepresentationTheory.Graded.DilationGroup N}

def phasedAction (K : RepresentationTheory.Graded.ReductiveAction R (coord True)) :
    RepresentationTheory.Graded.ReductiveAction R (wordCoordinates .lifted) := {
  K with
  reductive := by rw [phased_coordinates]; exact K.reductive
  reg_ad := by rw [phased_coordinates]; exact K.reg_ad }

theorem phasedAction_of (K : RepresentationTheory.Graded.ReductiveAction R (coord True)) :
    (phasedAction K).Maps K (.id _) (.id _) :=
  ⟨RepresentationTheory.Graded.DilationGroup.DilationMap.id _, by rw [phased_coordinates]; exact IsRegular.id, fun _ _ => rfl⟩

end JetRealization

end

end OAI.Geometry.ExoticSphere
