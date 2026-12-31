module

public import OAI.NumberTheory.Langlands.AG.Op.Calibrated
public import OAI.NumberTheory.Langlands.AG.BivHomotopy

/-! # Calibrated kernels and homotopy -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Op
section
variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [Limits.HasPullbacks C] [GradeLaw C]
  {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y}

lemma Homotopy.gradedIso_right {β : Op g} {d} (hb : β.Homotopy d) (hf : BRep f)
    {h : Z ⟶ X} (e : g ≫ f = h) :
    GradedIso (fun α : Op f => α.thenAs β e) d := by
  subst h
  refine ⟨hb.bijective.right_bijective hf hb.rep _, fun α i =>
    ⟨fun hd => ?_, fun hd => hd.thenAs hb.degree _⟩⟩
  intro T U _ u v p s j x hx
  obtain ⟨W,w,q,t⟩ := obtain_pb g v
  have := hf s
  apply hb.reflect t
  rw [← thenOp_act α β hf hb.rep, sub_sub]
  exact hd _ hx

lemma _root_.OAI.NumberTheory.Langlands.AG.BHomotopy.gradedIso {T U : C}
    {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (hu : BHomotopy u) (hf : BRep f)
    (s : IsPullback v p f u) :
    GradedIso (fun α : Op f => α.base s) 0 :=
  ⟨hu.bijective hf s, fun _ _ => by rw [add_zero]; exact ⟨hu.degree hf s, fun h => h.base s⟩⟩

end

open Space
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)] [GradeLaw (Space k)]
  {B L W Z : Space k} {j : W ⟶ B ×ₛ L} {θ : Op j} {d}

lemma Homotopy.calibrated (H : θ.Homotopy d) (hL : BHomotopy L.toPt) :
    θ.Calibrated d := by
  refine ⟨H.toStrong, ?_⟩
  intro X X' Y P Q f hf a t h b p s i c q r f' e
  have g := (hL.base h.flip).gradedIso hf s
  have g' := (H.base r).gradedIso_right (hf.base s) e
  rw [← zero_add d]
  exact g'.comp g fun _ => rfl

lemma Calibrated.thenAs (H : θ.Calibrated d)
    {g : Z ⟶ W} {β : Op g} {d'} (hb : β.Homotopy d')
    {jg : Z ⟶ B ×ₛ L} (w : g ≫ j = jg) :
    (θ.thenAs β w).Calibrated (d + d') := by
  subst jg
  refine ⟨H.toStrong.thenAs hb.toStrong _, ?_⟩
  intro X X' Y P Q f hf a t h b p s i c q r f' e
  obtain ⟨Q₁,c₁,q₁,r₁⟩ := obtain_pb j (prod.lift (b ≫ i) (p ≫ t))
  obtain ⟨q₂,r₂,e₂⟩ := split_pb r r₁
  have e' : q₂ ≫ q₁ ≫ p = f' := by rw [← Category.assoc, e₂, e]
  apply ((hb.base r₂).gradedIso_right
    ((H.rep.base r₁).comp (hf.base s)) e').comp (H.iso hf h s i r₁ rfl)
  intro α
  rw [calibrate_apply, calibrate_apply, thenAs_base _ _ H.rep hb.rep r₁ r₂ e₂]
  exact assoc _ _ _ (hf.base s) (H.rep.base r₁) (hb.rep.base r₂) ..

end OAI.NumberTheory.Langlands.AG.Op
