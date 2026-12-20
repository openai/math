module

public import OAI.NumberTheory.BSD.C07.Spin.Written
public import OAI.NumberTheory.BSD.Cat.Neutral.MapTensor

/-!
# Writing arrows on neutral models

Rules for integrality w.r.t. chosen models in a neutral stage.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07


namespace Written

variable {A B D : AC}

theorem through (F : A.Map B) [F.PresNeutral]
    {X Y : A.N.Obj} {f} (hf : Written A.nG X Y f) :
    Written B.nG (F.N.obj X) (F.N.obj Y) (F.G.map f) := by
  obtain ⟨g,rfl⟩ := hf
  exact ⟨_, F.nG_map_N g⟩

theorem comp_target (G : B.Map D) (F : A.Map B) [F.PresNeutral] [G.PresNeutral]
    (X : A.N.Obj) :
    Written D.nG (G.N.obj (F.N.obj X)) ((G.comp F).N.obj X)
      (G.G.obj (F.G.obj (A.nG.obj X))).id := by
  refine ⟨((G.nComp F).app X).symm.hom, ?_⟩
  let i := Iso.refl (G.G.obj (F.G.obj (A.nG.obj X)))
  have h : D.nG.mapIso ((G.nComp F).app X).symm = i :=
    (D.nG.mapIso_symm _).trans
      ((congrArg Iso.symm (G.nG_nComp F X)).trans (Iso.symm_refl _))
  exact congrArg Iso.hom h

theorem comp_source (G : B.Map D) (F : A.Map B) [F.PresNeutral] [G.PresNeutral]
    (X : A.N.Obj) :
    Written D.nG ((G.comp F).N.obj X) (G.N.obj (F.N.obj X))
      (G.G.obj (F.G.obj (A.nG.obj X))).id :=
  ⟨((G.nComp F).app X).hom, congrArg Iso.hom (G.nG_nComp F X)⟩

variable [A.Tensor] [A.Ntensor] {X Y X' Y' : A.N.Obj}

theorem tens {f g} (hf : Written A.nG X X' f) (hg : Written A.nG Y Y' g) :
    Written A.nG (X ⊗ₒ Y) (X' ⊗ₒ Y') (f ⊗ₕ g) := by
  obtain ⟨h,rfl⟩ := hf
  obtain ⟨k,rfl⟩ := hg
  exact ⟨_, A.nG_map_tens h k⟩

theorem braid (X Y : A.N.Obj) :
    Written A.nG (X ⊗ₒ Y) (Y ⊗ₒ X)
      ((A.nG.obj X).braid (A.nG.obj Y)).hom :=
  ⟨(X.braid Y).hom, rfl⟩

theorem assoc (X Y Z : A.N.Obj) :
    Written A.nG ((X ⊗ₒ Y) ⊗ₒ Z) (X ⊗ₒ (Y ⊗ₒ Z))
      ((A.nG.obj X).assoc (A.nG.obj Y) (A.nG.obj Z)).hom :=
  ⟨(X.assoc Y Z).hom, rfl⟩

theorem tens_id {f} (hf : Written A.nG X X' f) (Y : A.N.Obj) :
    Written A.nG (X ⊗ₒ Y) (X' ⊗ₒ Y) (f ⊗ₕ (A.nG.obj Y).id) :=
  hf.tens id

theorem id_tens {g} (hg : Written A.nG Y Y' g) (X : A.N.Obj) :
    Written A.nG (X ⊗ₒ Y) (X ⊗ₒ Y') ((A.nG.obj X).id ⊗ₕ g) :=
  id.tens hg

theorem tensIso [B.Tensor] [B.Ntensor]
    (F : A.Map B) [F.PresNeutral] [F.Monoidal] (X Y : A.N.Obj) :
    Written B.nG (F.N.obj (X ⊗ₒ Y)) (F.N.obj X ⊗ₒ F.N.obj Y)
      (F.G.tensIso (A.nG.obj X) (A.nG.obj Y)).hom :=
  ⟨(F.N.tensIso X Y).hom, congrArg Iso.hom (F.nG_tensIso X Y)⟩

end Written
end OAI.NumberTheory.BSD.Spin
