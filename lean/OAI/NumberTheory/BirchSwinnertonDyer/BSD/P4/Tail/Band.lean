module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict

/-!
# Diagrams of bands preserving depth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail

open CategoryTheory
open BSD.P4.Wide

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {I J : Type*} [Category* I] [Category* J]

/-- A strict diagram of bands. -/
def StrictDiagram (X : J ⥤ Band C) : Prop :=
  ∀ ⦃i j⦄ (f : i ⟶ j), (X.map f).Fits 1

namespace StrictDiagram

variable {X : J ⥤ Band C} (d : StrictDiagram X)
  {k l k' l' k'' l'' : ℝ}

lemma pre (d : StrictDiagram X) (F : I ⥤ J) : StrictDiagram (F ⋙ X) :=
  fun _ _ f => d (F.map f)

open Band.Hom

def band (k l : ℝ) : J ⥤ C where
  obj i := (X.obj i).B k l
  map f := (X.map f).app ((d f).refl k) ((d f).refl l)
  map_id i := by rw [congr_app (X.map_id i), app_id_self]
  map_comp f g := by rw [app_app, congr_app (X.map_comp f g)]

def tr (hk : k' ≤ k) (hl : l' ≤ l) : d.band k l ⟶ d.band k' l' where
  app i := (X.obj i).tr hk hl
  naturality _ _ f := ((d f).naturality hk hl).symm

lemma band_obj (k l) (i) : (d.band k l).obj i = (X.obj i).B k l := rfl

lemma band_map (k l) {i j} (f : i ⟶ j) :
    (d.band k l).map f = (X.map f).app ((d f).refl k) ((d f).refl l) := rfl

lemma tr_app (hk : k' ≤ k) (hl : l' ≤ l) (i) :
    (d.tr hk hl).app i = (X.obj i).tr hk hl := rfl

@[simp]
lemma tr_refl (k l) : d.tr (le_refl k) (le_refl l) = 𝟙 _ := by
  ext i
  exact (X.obj i).tr_refl ..

@[reassoc (attr := simp)]
lemma tr_tr (hk : k' ≤ k) (hl : l' ≤ l) (hk' : k'' ≤ k') (hl' : l'' ≤ l') :
    d.tr hk hl ≫ d.tr hk' hl' = d.tr (hk'.trans hk) (hl'.trans hl) := by
  ext i
  exact (X.obj i).tr_tr ..

end StrictDiagram
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail
