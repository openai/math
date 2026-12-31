module

public import OAI.NumberTheory.Langlands.AG.Vent
public import OAI.NumberTheory.Langlands.AG.Integrate

/-! # Computing frame mass in cohomology -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Vent
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {L D C X Y : Space k} {z : pt k ⟶ L} {c : C ⟶ L} {b : D ⟶ L} {f : D ⟶ C}
  {φ : Op f} {i : X ⟶ C} {j : Y ⟶ D} {e : Y ⟶ X}

lemma mass_cup (h : Vent z c b φ) (θ : Op c)
    (p : IsPullback i X.toPt c z) (q : IsPullback j e f i)
    {η : A D} {α : A X} (a : A.pull e α = A.pull j η) :
    mass z c φ ((θ.thenAs φ h.over).thenAs η (Category.id_comp _)) =
      (θ.base p).integral α := by
  rw [Op.integral_def]
  apply h.mass_eq p q
  have s := top_square p q h.over
  rw [Op.thenAs_base _ _ h.top (.id _) s (.id_vert j) (Category.id_comp _),
    Op.thenAs_base _ _ h.proper.rep h.rep p q (r := Y.toPt) rfl]
  have rx := (h.proper.base p).rep
  have re := h.rep.base q
  erw [Op.assoc (l := Y.toPt) _ _ _ rx (.id _) re _ _ (Category.comp_id _) rfl,
    Op.assoc (l := Y.toPt) _ _ _ rx re (.id _) _ _ (Category.id_comp _) rfl,
    ← A.pull_apply, ← a, A.pull_apply,
    Op.interchange _ _ (.id _) re (.id_vert e) (Category.comp_id _), Op.base_id]

end OAI.NumberTheory.Langlands.AG.Vent
