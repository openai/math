module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Local

/-! # Localization to one chart does nothing if the rise cuts act by isomorphisms -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Limits SharedCat
open scoped Cut

private theorem isoCocone {C J : Type*} [Category* C] [Category* J]
    (F : J ⥤ C) [HasColimit F] {x : C} (f : x ⟶ colimit F) (j : J)
    (a : ∀ i, x ⟶ F.obj i)
    (w : ∀ {i i'} (g : i ⟶ i'), a i ≫ F.map g = a i')
    (m : ∀ i, IsIso (a i))
    (t : ∀ i, a i ≫ colimit.ι F i = f) :
    IsIso f := by
  let c : Cocone F := ⟨x,⟨fun i => (show F.obj i ⟶ x from inv (a i)), by
    intro i i' g
    change F.map g ≫ inv (a i') = inv (a i) ≫ 𝟙 _
    rw [Category.comp_id, ← cancel_epi (a i), ← Category.assoc, w]
    simp⟩⟩
  refine ⟨colimit.desc F c, ?_,?_⟩
  · rw [← t j,Category.assoc,colimit.ι_desc]
    exact IsIso.hom_inv_id _
  · apply colimit.hom_ext
    intro i
    rw [← t i,← Category.assoc,colimit.ι_desc]
    simp [c]

section
variable {I : Type} [Finite I]
    {C : Type*} [Category* C] [Abelian C]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : Sh I T C}

theorem chart_all {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    {r : RayData I W T}
    [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    (hx : r.IsSheaf X) (d) (c)
    (k : ∀ w, IsIso (X.map (r.rise d c w))) :
    IsIso (Γπ X d c) := by
  have := hx.iso_toChart d c
  have : IsIso (r.raw (Γ X) d c) := by
    refine isoCocone (r.path d c ⋙ Γ X) _ 0 (fun w => (Γ X).map (r.rise d c w)) ?_ ?_
      (r.rise_locι d c)
    · intro i j g
      exact ((Γ X).map_comp (r.rise d c i) ((r.path d c).map g)).symm.trans
        (congrArg _ (Subsingleton.elim _ _))
    · intro i
      change IsIso ((sections I C).map (X.map _))
      infer_instance
  rw [← hx.toIsWeak.raw_toChart]
  infer_instance

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
