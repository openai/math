module

public import OAI.NumberTheory.Langlands.AG.BivHomotopy

/-! # Comparing strong orientations on tests -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op.Strong

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [Limits.HasPullbacks C]
  {X Y : C} {f : Y ⟶ X} {α : Op f} {d : ℤ}

lemma eval_injective [Good X] (ha : α.Strong d) {s : X ⟶ Y} (e : s ≫ f = 𝟙 X) :
    Function.Injective α.eval := by
  have hs := ha.rep.of_section e
  have := ha.rep.source
  obtain ⟨γ,g,-⟩ := ha.exists_divide hs e (Op.unit X)
  intro x y h
  apply_fun γ.eval at h
  rw [← thenAs_eval _ _ e hs, ← thenAs_eval _ _ e hs, g] at h
  simpa only [unit_eval] using h

lemma eval_bijective [Good X] (ha : α.Strong d) {β : Op f} {d'}
    (hb : β.Strong d') (h : Function.Bijective β.eval) :
    Function.Bijective α.eval := by
  have := ha.rep.source
  have e := Category.id_comp f
  have i := Category.id_comp (𝟙 Y)
  have r := BRep.id Y
  obtain ⟨u,p,-⟩ := ha.exists_divide r e β
  obtain ⟨v,q,-⟩ := hb.exists_divide r e α
  constructor
  · intro x y g
    apply h.injective
    rw [← p, thenAs_eval _ _ _ r, thenAs_eval _ _ _ r, g]
  · intro y
    obtain ⟨x,g⟩ := h.surjective (u.eval y)
    have c : u.thenAs v i = Op.unit Y := by
      apply ha.cancel r e
      rw [← Op.assoc _ _ _ ha.rep r r e e, p, q, thenAs_unit _ ha.rep]
    refine ⟨x, ?_⟩
    rw [← q, thenAs_eval _ _ _ r,g, ← thenAs_eval _ _ i r,c,unit_eval]

lemma homotopy (ha : α.Strong d) (h : BHomotopy f) : α.Homotopy d := by
  obtain ⟨β,d',hb⟩ := h
  refine ⟨ha, ?_⟩
  intro X Y _ a b c s
  rw [← base_eval]
  exact (ha.base s).eval_bijective (hb.toStrong.base s) (hb.base s).bijective.eval

end OAI.NumberTheory.Langlands.AG.Op.Strong
