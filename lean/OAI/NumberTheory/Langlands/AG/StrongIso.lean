module

public import OAI.NumberTheory.Langlands.AG.Strong

public section

open CategoryTheory Limits
namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] {X Y T U : C} {f : Y ⟶ X}

lemma Op.base_congr (α : Op f)
    {v v' : U ⟶ Y} {u u' : T ⟶ X} {p : U ⟶ T}
    (ev : v = v') (eu : u = u')
    {s : IsPullback v p f u} {t : IsPullback v' p f u'} :
    α.base s = α.base t := by subst v u; rfl

lemma BEquiv.strong_iso [HasPullbacks C] (f : Y ⟶ X) [IsIso f] :
    (BEquiv.iso f).op.Strong 0 := by
  have s : IsPullback (𝟙 _) (𝟙 _) f f := .of_horiz_isIso ⟨rfl⟩
  refine Op.Strong.of_diagonal (.iso _) (BEquiv.iso f).op_degree s
    (Category.id_comp _) (Category.id_comp _) (δ := Op.unit _) ?_ ?_
  · rw [neg_zero]; exact Op.unit_degree Y
  · rw [Op.thenAs_unit _ (.id _)]
    exact (BEquiv.iso f).op_base s

end OAI.NumberTheory.Langlands.AG
