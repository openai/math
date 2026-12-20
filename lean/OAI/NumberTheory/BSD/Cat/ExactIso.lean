module
public import OAI.NumberTheory.BSD.Cat.FunDefs
import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# Invariance of exactness under isomorphism

See also `OAI.NumberTheory.BSD.Cat.ExactCriteria` for the version across a link.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

variable {C : Stage} {X Y Z X' Y' Z' : C.Obj}
variable {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} {f' : X' ⟶ₒ Y'} {g' : Y' ⟶ₒ Z'}

private theorem rel (ex : X ≅ₒ X') (ey : Y ≅ₒ Y')
    (h : ey.hom.comp f = f'.comp ex.hom) :
    (⟨ex⟩ : (AddFun.id C).Link X X').relHom ⟨ey⟩ f f' :=
  (AddFun.Link.relHom_iff _ _).mpr h

theorem injective_iff_of_iso (ex : X ≅ₒ X') (ey : Y ≅ₒ Y')
    (h : ey.hom.comp f = f'.comp ex.hom) :
    Function.Injective f ↔ Function.Injective f' :=
  (rel ex ey h).map_injective_iff

theorem surjective_iff_of_iso (ex : X ≅ₒ X') (ey : Y ≅ₒ Y')
    (h : ey.hom.comp f = f'.comp ex.hom) :
    Function.Surjective f ↔ Function.Surjective f' :=
  (rel ex ey h).map_surjective_iff

theorem bijective_iff_of_iso (ex : X ≅ₒ X') (ey : Y ≅ₒ Y')
    (h : ey.hom.comp f = f'.comp ex.hom) :
    Function.Bijective f ↔ Function.Bijective f' :=
  and_congr (injective_iff_of_iso ex ey h) (surjective_iff_of_iso ex ey h)

theorem exact_iff_of_iso (ex : X ≅ₒ X') (ey : Y ≅ₒ Y') (ez : Z ≅ₒ Z')
    (h : ey.hom.comp f = f'.comp ex.hom) (k : ez.hom.comp g = g'.comp ey.hom) :
    f.Exact g ↔ f'.Exact g' :=
  (rel ex ey h).map_exact_iff (rel ey ez k)

theorem Exact.transport (u : f.Exact g) (ex : X ≅ₒ X') (ey : Y ≅ₒ Y') (ez : Z ≅ₒ Z')
    (h : ey.hom.comp f = f'.comp ex.hom) (k : ez.hom.comp g = g'.comp ey.hom) :
    f'.Exact g' :=
  (exact_iff_of_iso ex ey ez h k).mp u

theorem lexact_iff_of_iso (ex : X ≅ₒ X') (ey : Y ≅ₒ Y') (ez : Z ≅ₒ Z')
    (h : ey.hom.comp f = f'.comp ex.hom) (k : ez.hom.comp g = g'.comp ey.hom) :
    f.LExact g ↔ f'.LExact g' :=
  (rel ex ey h).map_lexact_iff (rel ey ez k)

theorem LExact.transport (u : f.LExact g) (ex : X ≅ₒ X') (ey : Y ≅ₒ Y') (ez : Z ≅ₒ Z')
    (h : ey.hom.comp f = f'.comp ex.hom) (k : ez.hom.comp g = g'.comp ey.hom) :
    f'.LExact g' :=
  (lexact_iff_of_iso ex ey ez h k).mp u

theorem rexact_iff_of_iso (ex : X ≅ₒ X') (ey : Y ≅ₒ Y') (ez : Z ≅ₒ Z')
    (h : ey.hom.comp f = f'.comp ex.hom) (k : ez.hom.comp g = g'.comp ey.hom) :
    f.RExact g ↔ f'.RExact g' :=
  (rel ex ey h).map_rexact_iff (rel ey ez k)

theorem RExact.transport (u : f.RExact g) (ex : X ≅ₒ X') (ey : Y ≅ₒ Y') (ez : Z ≅ₒ Z')
    (h : ey.hom.comp f = f'.comp ex.hom) (k : ez.hom.comp g = g'.comp ey.hom) :
    f'.RExact g' :=
  (rexact_iff_of_iso ex ey ez h k).mp u

theorem short_iff_of_iso (ex : X ≅ₒ X') (ey : Y ≅ₒ Y') (ez : Z ≅ₒ Z')
    (h : ey.hom.comp f = f'.comp ex.hom) (k : ez.hom.comp g = g'.comp ey.hom) :
    f.Short g ↔ f'.Short g' :=
  (rel ex ey h).map_short_iff (rel ey ez k)

theorem Short.transport (u : f.Short g) (ex : X ≅ₒ X') (ey : Y ≅ₒ Y') (ez : Z ≅ₒ Z')
    (h : ey.hom.comp f = f'.comp ex.hom) (k : ez.hom.comp g = g'.comp ey.hom) :
    f'.Short g' :=
  (short_iff_of_iso ex ey ez h k).mp u

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
