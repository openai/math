module

public import OAI.NumberTheory.Langlands.DG.Lin
public import OAI.NumberTheory.Langlands.DG.Whisk
public import OAI.NumberTheory.Langlands.DG.Strict.Trans
import OAI.NumberTheory.Langlands.DG.Discrete
import OAI.NumberTheory.Langlands.DG.Quasi

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Whiskering in ordinary linear categories.
-/

open CategoryTheory

variable {A B C : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C]
  [Preadditive A] [Preadditive B] [Preadditive C] [Linear ℚ A] [Linear ℚ B] [Linear ℚ C]

namespace lin

theorem map_id (A : Type*) [Category.{0} A] [Preadditive A] [Linear ℚ A] :
    map (𝟭 A) = Strict.id (lin A) := rfl

theorem map_comp (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] :
    map (F ⋙ G) = (map G).comp (map F) := rfl

theorem map_enh_comp (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] :
    (map (F ⋙ G)).enh = (map G).enh.comp (map F).enh :=
  by rw [map_comp,Strict.comp_enh]

theorem enh_map (F : A ⥤ B) [F.Additive] {x y : A} (f : x ⟶ y) :
    (map F).enh.h.map ((ι A).map f) = (ι B).map (F.map f) :=
  (map F).enh_h_map _

variable {F G H : A ⥤ B} [F.Additive] [G.Additive] [H.Additive]

def trans (α : F ⟶ G) : (map F).Trans (map G) where
  app x := z B (α.app x)
  nat f := α.naturality f

def map2 (α : F ⟶ G) : (map F).enh ⟶ (map G).enh :=
  (trans α).enh

theorem atV_map2 (α : F ⟶ G) (x : A) :
    atV (map2 α) x = (ι B).map (α.app x) :=
  (trans α).atV_enh x

private theorem extAt {f g : Enh (lin A) (lin B)} {u v : f ⟶ g}
    (e : ∀ x : A, atV u x = atV v x) : u = v := by
  apply (bijective f g ?_).injective
  · exact NatTrans.ext (funext e)
  intro x y n hn
  rw [Ch.subsingleton_iff]
  intro b hb _
  have : b = 0 := by
    by_contra nz
    exact hn.ne (hb.unique (deg B b) nz)
  exact ⟨0,Deg.zero ..,by rw [map_zero,this]⟩

theorem aligned_at {f g f' g' : Enh (lin A) (lin B)} {u : f ⟶ g} {v : f' ⟶ g'}
    (s : f = f') (t : g = g') (e : ∀ x : A, Aligned (atV u x) (atV v x)) : Aligned u v := by
  subst f' g'
  exact .of_eq (extAt (fun x => (e x).eq))

set_option backward.isDefEq.respectTransparency.types false in
theorem map2_id (F : A ⥤ B) [F.Additive] :
    map2 (𝟙 F) = 𝟙 (map F).enh :=
  extAt (fun x => by rw [atV_map2,atV_id]; exact (ι B).map_id _)

theorem map2_comp (α : F ⟶ G) (β : G ⟶ H) :
    map2 (α ≫ β) = map2 α ≫ map2 β :=
  extAt (fun x => by erw [atV_map2,atV_comp,atV_map2,atV_map2]; exact (ι B).map_comp _ _)

theorem map2_add (α β : F ⟶ G) : map2 (α + β) = map2 α + map2 β :=
  extAt (fun x => by erw [atV_map2,atV_add,atV_map2,atV_map2]; exact (ι B).map_add)

theorem map2_zero : map2 (0 : F ⟶ G) = 0 :=
  extAt (fun x => by erw [atV_map2,atV_zero]; exact (ι B).map_zero ..)

instance (α : F ⟶ G) [IsIso α] : IsIso (map2 α) :=
  ⟨map2 (inv α), by rw [← map2_comp,IsIso.hom_inv_id,map2_id],
    by rw [← map2_comp,IsIso.inv_hom_id,map2_id]⟩

theorem map2_left (K : C ⥤ A) [K.Additive] (α : F ⟶ G) :
    Aligned (map2 (Functor.whiskerLeft K α)) (preMap (map K).enh (map2 α)) := by
  refine aligned_at (map_enh_comp ..) (map_enh_comp ..) (fun x => ?_)
  erw [atV_map2,atV_preMap]
  exact .of_eq (atV_map2 α (K.obj x)).symm

theorem map2_right (α : F ⟶ G) (K : B ⥤ C) [K.Additive] :
    Aligned (map2 (Functor.whiskerRight α K)) (postMap (map K).enh (map2 α)) := by
  refine aligned_at (map_enh_comp ..) (map_enh_comp ..) (fun x => ?_)
  erw [atV_map2,atV_postMap,atV_map2]
  exact .of_eq (enh_map K _).symm

theorem map2_aligned {F' G' : A ⥤ B} [F'.Additive] [G'.Additive]
    {α : F ⟶ G} {β : F' ⟶ G'}
    (h : Aligned α β) : Aligned (map2 α) (map2 β) := by cases h; constructor

end lin
end OAI.NumberTheory.Langlands.DG
