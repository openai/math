module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (G : GS R)

/-- Translation, as a scheme morphism. -/
def translate (y : G.pts R) : G.space ⟶ G.space where
  app f := fun (x : G.pt f) => x + G.map f (g := f) rfl y
  naturality := by
    intro S T _ _ f g i h x
    change G.pt f at x
    subst g
    change G.map i (g := i.comp f) rfl (x : G.pt f) + _ = G.map i rfl _
    rw [map_add, map_map]

lemma translate_app (y : G.pts R) (f : R →+* S) (x : G.pt f) :
    (G.translate y).app f x = x + G.map f (g := f) rfl y := rfl

lemma translate_onPts [Algebra R S] (y : G.pts R) (x : G.pts S) :
    (G.translate y).onPts S x = x + G.extend R S y := rfl

@[simp] lemma translate_zero : G.translate 0 = 𝟙 _ := by
  ext S _ f x
  rw [translate_app, Sch.id_app, map_zero, add_zero]

lemma translate_add (y z : G.pts R) : G.translate (y+z) = G.translate y ≫ G.translate z := by
  ext S _ f x
  rw [translate_app, Sch.comp_app, translate_app, translate_app, map_add, add_assoc]

def translateIso (y : G.pts R) : G.space ≅ G.space :=
  ⟨G.translate y, G.translate (-y), by simp [← translate_add], by simp [← translate_add]⟩

instance (y : G.pts R) : IsIso (G.translate y) := (G.translateIso y).isIso_hom

lemma translate_bc (y : G.pts R) (a : R →+* S) :
    (G.translate y).bc a = (G.bc a).translate (G.map a rfl y) := by
  ext T _ f x
  change G.pt (f.comp a) at x
  change x + G.map _ (g := f.comp a) _ y = x + G.map f _ (G.map a (g := a) rfl y)
  rw [map_map]

lemma translate_comp {H : GS R} (u : G ⟶ H) (y : G.pts R) :
    G.translate y ≫ u.space = u.space ≫ H.translate (u.onPts R y) := by
  ext S _ f x
  change G.pt f at x
  change u.app f (x + _) = u.app f x + _
  rw [map_add, u.naturality]

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
