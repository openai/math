module

public import OAI.NumberTheory.Langlands.DG.DGDMap
public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.DG.AtV

/-! # Underlying functors of arrows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

universe u

section
variable {A : DGCat.{0}} {B : DGCat.{u}} {F G : Enh A B}

/-- Underlying natural transformation of an enhanced one. -/
@[instance_reducible] def natH (u : F ⟶ G) : F.h ⟶ G.h where
  app := atV u
  naturality _ _ f := by
    obtain ⟨f,rfl⟩ := A.π_surjective f
    rw [F.h_map_arm, G.h_map_arm]
    exact atV_naturality ..

/-- Underlying natural iso of an enhanced one. -/
def isoH (i : F ≅ G) : F.h ≅ G.h where
  hom := natH i.hom
  inv := natH i.inv
  hom_inv_id := NatTrans.ext (funext (atV_hom_inv_id i))
  inv_hom_id := NatTrans.ext (funext (atV_inv_hom_id i))

end

variable {A B C : DGCat.{0}}

namespace DMap

/-- Underlying functor of chosen representative. -/
def h (F : A ⟶ B) : A.Obj ⥤ B.Obj := F.rep.h

abbrev obj (F : A ⟶ B) : A.Obj → B.Obj := F.h.obj

instance (F : A ⟶ B) : F.h.Additive := inferInstanceAs F.rep.h.Additive

def hMk (F : Enh A B) : (mk F).h ≅ F.h := isoH (mkRepIso F)

def hId (A : DGCat.{0}) : h (𝟙 A) ≅ 𝟭 A.Obj := isoH (repId A) ≪≫ eqToIso A.eta_h

def hComp (F : A ⟶ B) (G : B ⟶ C) : (F ≫ G).h ≅ F.h ⋙ G.h :=
  isoH (repComp F G) ≪≫ eqToIso (G.rep.comp_h _)


def objMk (F : Enh A B) (X) : (mk F).obj X ≅ F.ob X := (hMk F).app X

def objId (A : DGCat.{0}) (X) : obj (𝟙 A) X ≅ X := (hId A).app X

def objComp (F : A ⟶ B) (G : B ⟶ C) (X) : (F ≫ G).obj X ≅ G.obj (F.obj X) := (hComp F G).app X

def hUnit (F : A ⟶ B) [IsIso F] : 𝟭 A.Obj ≅ F.h ⋙ h (inv F) :=
  (hId A).symm ≪≫ eqToIso (congrArg h (IsIso.hom_inv_id F).symm) ≪≫ hComp F _

def hCounit (F : A ⟶ B) [IsIso F] : h (inv F) ⋙ F.h ≅ 𝟭 B.Obj :=
  (hComp _ F).symm ≪≫ eqToIso (congrArg h (IsIso.inv_hom_id F)) ≪≫ hId B

instance (F : A ⟶ B) [IsIso F] : F.h.IsEquivalence := .mk' _ F.hUnit F.hCounit

end DMap

def Strict.hArr (F : Strict A B) : F.arr.h ≅ F.h :=
  DMap.hMk _ ≪≫ eqToIso F.enh_h

end OAI.NumberTheory.Langlands.DG
