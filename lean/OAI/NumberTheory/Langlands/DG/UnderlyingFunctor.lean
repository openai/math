module

public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.DG.Component

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u
open CategoryTheory

variable {C : DGCat.{0}} {D : DGCat.{u}} {F G : Enh C D}

@[reassoc] theorem atV_nat (α : F ⟶ G) {X Y : C.Obj} (f : X ⟶ Y) :
    F.h.map f ≫ atV α Y = atV α X ≫ G.h.map f := by
  obtain ⟨f,rfl⟩ := C.π_surjective f
  rw [DGCat.Obj.h_map_arm,DGCat.Obj.h_map_arm]
  exact atV_naturality α _

/-- Forgetful to ordinary functors. -/
@[instance_reducible]
def underlying (C : DGCat.{0}) (D : DGCat) : Enh C D ⥤ (C.Obj ⥤ D.Obj) where
  obj F := F.h
  map α :=
    { app := atV α
      naturality := fun _ _ => atV_nat α }
  map_id F := NatTrans.ext (funext (atV_id F))
  map_comp α β := NatTrans.ext (funext (atV_comp α β))

def underlyingIso (e : F ≅ G) : F.h ≅ G.h := (underlying C D).mapIso e

theorem atV_pre {K : Shape} (f : Diag K C) (α : F ⟶ G) (i : K.Obj) :
    atV ((f.pre D).h.map α) i = atV α (f.ob i) :=
  atV_pull f.barMap α i

end OAI.NumberTheory.Langlands.DG
