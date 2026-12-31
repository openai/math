module

public import OAI.NumberTheory.Langlands.DG.Enh
public import OAI.NumberTheory.Langlands.DG.AtV
public import OAI.NumberTheory.Langlands.DG.Vertical

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory

namespace Strict

variable {C D : DGCat}

/-- Strict natural transformation. -/
structure Trans (F G : Strict C D) where
  app (X) : D.Z (F.obj X) (G.obj X)
  nat {X Y} (f : C.hom X Y) :
    D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

namespace Trans

variable {F G : Strict C D} (α : F.Trans G)

def h : F.h ⟶ G.h where
  app X := D.π (α.app X)
  naturality X Y f := by
    obtain ⟨f,rfl⟩ := C.π_surjective f
    rw [h_map_π,h_map_π,← DGCat.π_zcomp,← DGCat.π_zcomp]
    exact congrArg D.π (Subtype.ext (α.nat f.1))

theorem h_app (X) : α.h.app X = D.π (α.app X) := rfl

variable {A : DGCat.{0}} {P Q : Strict A D} (β : P.Trans Q)

def enhZ : (A ⇉ D).Z P.enh Q.enh :=
  Diag.strict _ _ β.app (fun a => by rw [enh_on,enh_on]; exact β.nat _)

theorem vert_enhZ (X) : (vert D (K := A.bar) X).zmap β.enhZ = β.app X :=
  Diag.vert_strict ..

def enh : P.enh ⟶ Q.enh :=
  (A ⇉ D).π β.enhZ

theorem atV_enh (X) : atV β.enh X = β.h.app X := by
  rw [atV,enh,h_map_π,vert_enhZ,h_app]

end Trans
end Strict
end OAI.NumberTheory.Langlands.DG
