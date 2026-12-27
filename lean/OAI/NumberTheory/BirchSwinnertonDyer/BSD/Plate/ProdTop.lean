module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ProdCat
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The strict product choice in topological spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

instance : ProdCat TopCat.{u} where
  prod X Y := TopCat.of (X × Y)
  fst _ _ := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  snd _ _ := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  fork f g := TopCat.ofHom ⟨fun x => (f x, g x), f.hom.continuous.prodMk g.hom.continuous⟩
  fork_fst _ _ := rfl
  fork_snd _ _ := rfl
  ext h k := TopCat.ext fun x => Prod.ext
    (ConcreteCategory.congr_hom h x) (ConcreteCategory.congr_hom k x)

namespace ProdCat

variable {X X' Y Y' A : TopCat.{u}}

lemma topCat_prod : X ×ᶜ Y = TopCat.of (X × Y) := rfl

@[simp] lemma topCat_fst (z : ↑(X ×ᶜ Y)) : fst X Y z = z.1 := rfl

@[simp] lemma topCat_snd (z : ↑(X ×ᶜ Y)) : snd X Y z = z.2 := rfl

@[simp] lemma topCat_fork (f : A ⟶ X) (g : A ⟶ Y) (z : A) :
    fork f g z = (f z, g z) := rfl

@[simp] lemma topCat_pm (f : X ⟶ X') (g : Y ⟶ Y') (z : ↑(X ×ᶜ Y)) :
    pm f g z = (f z.1, g z.2) := rfl

end ProdCat
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
