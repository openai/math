module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceMap

/-!
# Restriction with coefficients

Combine `FaceMap.res` with a map of diagrams; this cuts down
associativity/defeq issues in applications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.FaceMap

open CategoryTheory Limits

variable {ι κ L : Type*} [Preorder ι] [Preorder κ] [Preorder L]
variable {c : Cell ι} {d : Cell κ} {e : Cell L}
variable {C : Type*} [Category* C] [Preadditive C]
variable [c.HasCochain C] [d.HasCochain C] [e.HasCochain C]
variable {X X' : κ ⥤ C} {Y Y' : ι ⥤ C} (f : FaceMap c d)

/-- Restriction along a map of cells, followed by a map of coefficients. -/
def resWith (a : f.functor ⋙ X ⟶ Y) : d.cochain X ⟶ c.cochain Y :=
  f.res X ≫ c.cochainMap a

@[reassoc]
lemma resWith_π (a : f.functor ⋙ X ⟶ Y) (n i) :
    (f.resWith a).f n ≫ c.π Y n i = d.π X n (f i) ≫ a.app i := by
  simp only [resWith, HomologicalComplex.comp_f, Category.assoc, cochainMap_π, res_π_assoc]

lemma resWith_id (X : κ ⥤ C) :
    f.resWith (𝟙 (f.functor ⋙ X)) = f.res X := by
  have h : c.cochainMap (𝟙 (f.functor ⋙ X)) = 𝟙 _ := c.cochainFunctor.map_id _
  rw [resWith,h,Category.comp_id]



lemma id_resWith (a : Y ⟶ Y') :
    (id c).resWith (X:=Y) a = c.cochainMap a := by
  unfold resWith
  erw [res_id,Category.id_comp]

/-- Compounded restriction in terms of pointwise composites. -/
lemma comp_resWith (g : FaceMap d e) {Z : L ⥤ C}
    (a : f.functor ⋙ X ⟶ Y) (b : g.functor ⋙ Z ⟶ X)
    (r : (f.trans g).functor ⋙ Z ⟶ Y)
    (h : ∀ i, b.app (f i) ≫ a.app i = r.app i) :
    g.resWith b ≫ f.resWith a = (f.trans g).resWith r := by
  ext n
  apply π_ext
  intro i _
  rw [HomologicalComplex.comp_f, Category.assoc, resWith_π,
    ← Category.assoc, resWith_π, resWith_π]
  erw [Category.assoc,h]
  rfl


lemma resWith_naturality (a : f.functor ⋙ X ⟶ Y) (b : f.functor ⋙ X' ⟶ Y')
    (x : X ⟶ X') (y : Y ⟶ Y')
    (h : ∀ i, x.app (f i) ≫ b.app i = a.app i ≫ y.app i) :
    d.cochainMap x ≫ f.resWith b = f.resWith a ≫ c.cochainMap y := by
  ext n
  apply π_ext
  intro i _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, resWith_π,
    ← Category.assoc, cochainMap_π]
  conv_rhs => rw [Category.assoc, cochainMap_π, resWith_π_assoc]
  erw [Category.assoc,h]

lemma post_resWith (a : f.functor ⋙ X ⟶ Y) (b : f.functor ⋙ X ⟶ Y')
    (y : Y ⟶ Y') (h : ∀ i, a.app i ≫ y.app i = b.app i) :
    f.resWith a ≫ c.cochainMap y = f.resWith b := by
  rw [← id_resWith]
  exact (id c).comp_resWith f (X := Y) y a b h

lemma pre_resWith (a : f.functor ⋙ X ⟶ Y) (b : f.functor ⋙ X' ⟶ Y)
    (x : X ⟶ X') (h : ∀ i, x.app (f i) ≫ b.app i = a.app i) :
    d.cochainMap x ≫ f.resWith b = f.resWith a := by
  rw [← id_resWith]
  exact f.comp_resWith (id d) (Z := X) b x a h

private lemma congr_aux {k l : L} {Z : L ⥤ C} {R : C}
    (hk : k = l) (x : Z.obj k ⟶ R) (y : Z.obj l ⟶ R)
    (h : x = Z.map (homOfLE hk.le) ≫ y) (n) :
    e.π Z n k ≫ x = e.π Z n l ≫ y := by
  subst l; simp [h]

/-- Commuting square of four restrictions. -/
lemma square_resWith {κ' : Type*} [Preorder κ'] {d' : Cell κ'} [d'.HasCochain C]
    (g : FaceMap d e) (f' : FaceMap c d') (g' : FaceMap d' e)
    {Z : L ⥤ C} {W : κ' ⥤ C}
    (a : f.functor ⋙ X ⟶ Y) (b : g.functor ⋙ Z ⟶ X)
    (a' : f'.functor ⋙ W ⟶ Y) (b' : g'.functor ⋙ Z ⟶ W)
    (h : ∀ i, g (f i) = g' (f' i))
    (k : ∀ i, b.app (f i) ≫ a.app i =
      Z.map (homOfLE (h i).le) ≫ b'.app (f' i) ≫ a'.app i) :
    g.resWith b ≫ f.resWith a = g'.resWith b' ≫ f'.resWith a' := by
  ext n
  apply π_ext
  intro i _
  simp only [HomologicalComplex.comp_f, Category.assoc, resWith_π]
  erw [resWith_π_assoc, resWith_π_assoc]
  exact congr_aux (h i) _ _ (k i) n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.FaceMap
