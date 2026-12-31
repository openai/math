module

public import OAI.NumberTheory.Langlands.AG.CalibrationHomotopy
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! Cancel a homotopy over a calibrated kernel. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)] [GradeLaw (Space k)]
  {B L W Z : Space k} {j : W ⟶ B ×ₛ L} {θ : Op j} {d}

lemma Homotopy.calibrated_cancel {g : Z ⟶ W} {β : Op g} {d'} (hb : β.Homotopy d')
    (hj : BRep j) {jg : Z ⟶ B ×ₛ L} {w : g ≫ j = jg}
    (H : (θ.thenAs β w).Calibrated (d + d')) :
    θ.Calibrated d := by
  subst jg
  refine ⟨(hb.strong_iff hj rfl).mp H.toStrong, ?_⟩
  intro X X' Y P Q f hf a t h b p s i c q r f' e
  subst f'
  obtain ⟨_,_,z,S⟩ := obtain_pb g c
  have := H.iso hf h s i (S.paste_vert r) rfl
  refine ((hb.base S).gradedIso_right ((hj.base r).comp (hf.base s)) (Category.assoc z q p).symm)
    |>.cancel_left this fun α => ?_
  rw [calibrate_apply,calibrate_apply, thenAs_base _ _ hj hb.rep r S rfl]
  exact assoc _ _ _ (hf.base s) (hj.base r) (hb.rep.base S) ..

end OAI.NumberTheory.Langlands.AG.Op
