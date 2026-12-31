module

public import OAI.NumberTheory.Langlands.AG.Units

/-! Retargeting along isomorphisms. -/

public section
open CategoryTheory CategoryTheory.Limits
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
    {X Y Z W : C} {j : X ⟶ Z} {i : Y ⟶ Z} {q : X ⟶ Y}

lemma retarget [IsIso i] (a : Op j) (h : BRep j)
    (s : IsPullback (𝟙 X) q j i) (e : q ≫ i = j) :
    (BEquiv.iso i).op.thenAs (a.base s) e = a := by
  have t : IsPullback i i (𝟙 _) (𝟙 _) := .of_vert_isIso (by constructor; simp)
  have g := thenAs_base (unit Z) a (e := Category.comp_id _) (.id _) h t s e (IsPullback.id_horiz j)
  rw [unit_thenAs _ h,base_id,unit,BEquiv.op_base] at g
  exact g.symm

end OAI.NumberTheory.Langlands.AG.Op

