module

public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
public import OAI.NumberTheory.BSD.Cat.Neutral.Map
public import OAI.NumberTheory.BSD.C03.Strong.Tens

/-!
# Tensor structure on the induced neutral functor

Given a monoidal arithmetic map preserving neutrality between categories
with neutral tensor closure.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Map

variable {A B : AC} [A.Tensor] [B.Tensor]

private theorem iso_aux {S T : Stage} [S.Tensor] [T.Tensor]
    (F : AddFun S T) [F.Monoidal] (X Y : S.Obj) :
    (F.root X).tens (F.root Y) = ⟨F.tensIso X Y⟩ := by
  apply AddFun.Link.ext
  apply Iso.ext_hom
  change ((F.obj X).id ⊗ₕ (F.obj Y).id) ∘ₒ _ = _
  rw [id_tens_id]
  rfl

variable (F : Map A B) [F.Monoidal]

theorem nTens_comm (X Y : A.Bundle) : (F.bundle (X ⊗ᵦ Y)).link.relIso
    (F.bundle X ⊗ᵦ F.bundle Y).link (F.C.tensIso X.obj Y.obj) (F.G.tensIso X.fiber Y.fiber) := by
  let l : F.Link (X ⊗ᵦ Y) (F.bundle X ⊗ᵦ F.bundle Y) := {
    obj := ⟨F.C.tensIso X.obj Y.obj⟩
    fiber := ⟨F.G.tensIso X.fiber Y.fiber⟩
    comm := by
      rw [← iso_aux, ← iso_aux]
      exact (F.root X).comm.tens (F.root Y).comm F.monoidal_sq
  }
  exact l.iso.comm

theorem nUnit_comm :
    (F.bundle A.unit).link.relIso B.unit.link F.C.unitIso F.G.unitIso :=
  (show F.Link A.unit B.unit from
    ⟨_, _, F.sq.compat_unit F.monoidal_sq⟩).iso.comm

variable [A.Ntensor] [B.Ntensor] [F.PresNeutral]

def nTens (X Y : A.N.Obj) : F.N.obj (X ⊗ₒ Y) ≅ₒ F.N.obj X ⊗ₒ F.N.obj Y :=
  B.ofNbIso _ _ {
    obj := F.C.tensIso (A.nC.obj X) (A.nC.obj Y)
    fiber := F.G.tensIso (A.nG.obj X) (A.nG.obj Y)
    comm := F.nTens_comm (A.nb X) (A.nb Y)
  }

def nUnit : F.N.obj A.N.unit ≅ₒ B.N.unit :=
  B.ofNbIso _ _ {
    obj := F.C.unitIso
    fiber := F.G.unitIso
    comm := F.nUnit_comm
  }

instance : F.N.Monoidal where
  tens := F.nTens
  unit := F.nUnit
  naturality f g := B.nG.injective_map
    (F.G.tensIso_nat (A.nG.map f) (A.nG.map g))
  assoc X Y Z := B.nG.injective_map
    (AddFun.Monoidal.assoc (F := F.G) (A.nG.obj X) (A.nG.obj Y) (A.nG.obj Z))
  braid X Y := B.nG.injective_map
    (AddFun.Monoidal.braid (F := F.G) (A.nG.obj X) (A.nG.obj Y))
  unitLeft X := B.nG.injective_map
    (AddFun.Monoidal.unitLeft (F := F.G) (A.nG.obj X))
  unitRight X := B.nG.injective_map
    (AddFun.Monoidal.unitRight (F := F.G) (A.nG.obj X))

theorem nG_tensIso (X Y : A.N.Obj) :
    B.nG.mapIso (F.N.tensIso X Y) = F.G.tensIso (A.nG.obj X) (A.nG.obj Y) := rfl

theorem nG_unitIso :
    B.nG.mapIso F.N.unitIso = F.G.unitIso := rfl

theorem nC_tensIso (X Y : A.N.Obj) :
    B.nC.mapIso (F.N.tensIso X Y) = F.C.tensIso (A.nC.obj X) (A.nC.obj Y) := by
  change B.nC.mapIso (F.nTens X Y) = _
  unfold nTens
  exact B.nC_mapIso_ofNbIso _

theorem nC_unitIso :
    B.nC.mapIso F.N.unitIso = F.C.unitIso := by
  change B.nC.mapIso F.nUnit = _
  unfold nUnit
  exact B.nC_mapIso_ofNbIso _

theorem monoidal_nSqG : F.nSqG.toNatIso.IsMonoidal where
  tens X Y := by
    constructor
    rw [AddFun.comp_tensIso_hom, AddFun.comp_tensIso_hom]
    symm
    change (_ ∘ₒ F.G.map (A.nG.obj X ⊗ₒ A.nG.obj Y).id) ∘ₒ _ =
      ((F.G.obj (A.nG.obj X)).id ⊗ₕ (F.G.obj (A.nG.obj Y)).id) ∘ₒ _
    rw [F.G.map_id, id_tens_id]
    rfl
  unit := by
    constructor
    rw [AddFun.comp_unitIso_hom, AddFun.comp_unitIso_hom]
    symm
    change (_ ∘ₒ F.G.map A.G.unit.id) ∘ₒ _ = _
    rw [F.G.map_id]
    rfl

theorem monoidal_nSqC : F.nSqC.toNatIso.IsMonoidal where
  tens X Y := by
    constructor
    rw [AddFun.comp_tensIso_hom, AddFun.comp_tensIso_hom]
    symm
    change (_ ∘ₒ F.C.map (A.nC.obj X ⊗ₒ A.nC.obj Y).id) ∘ₒ _ =
      ((F.C.obj (A.nC.obj X)).id ⊗ₕ (F.C.obj (A.nC.obj Y)).id) ∘ₒ _
    rw [F.C.map_id, id_tens_id]
    exact (congrArg Iso.hom (F.nC_tensIso X Y)).symm
  unit := by
    constructor
    rw [AddFun.comp_unitIso_hom, AddFun.comp_unitIso_hom]
    symm
    change (_ ∘ₒ F.C.map A.C.unit.id) ∘ₒ _ = _
    rw [F.C.map_id]
    exact (congrArg Iso.hom F.nC_unitIso).symm

theorem nG_packIso {n : ℕ} (X : Fin n → A.N.Obj) :
    B.nG.mapIso (F.N.packIso X) = F.G.packIso (fun i => A.nG.obj (X i)) := by
  have h := (AddFun.TCompatible.pack F.monoidal_nSqG F.nSqG.toNatIso.sq X).w
  rw [AddFun.comp_packIso_hom, AddFun.comp_packIso_hom,
    A.nG_packIso, B.nG_packIso, Iso.refl_hom, Iso.refl_hom, F.G.map_id] at h
  change Hom.pack (fun i => (F.G.obj (A.nG.obj (X i))).id) ∘ₒ _ = _ at h
  rw [pack_id] at h
  exact Iso.ext_hom h

theorem nG_tensorIso {ι : Type*} [Finite ι] (X : ι → A.N.Obj) :
    B.nG.mapIso (F.N.tensorIso X) = F.G.tensorIso (fun i => A.nG.obj (X i)) :=
  F.nG_packIso _

theorem nC_packIso {n : ℕ} (X : Fin n → A.N.Obj) :
    B.nC.mapIso (F.N.packIso X) = F.C.packIso (fun i => A.nC.obj (X i)) := by
  have h := (AddFun.TCompatible.pack F.monoidal_nSqC F.nSqC.toNatIso.sq X).w
  rw [AddFun.comp_packIso_hom, AddFun.comp_packIso_hom,
    A.nC_packIso, B.nC_packIso, Iso.refl_hom, Iso.refl_hom, F.C.map_id] at h
  change Hom.pack (fun i => (F.C.obj (A.nC.obj (X i))).id) ∘ₒ _ = _ at h
  rw [pack_id] at h
  exact Iso.ext_hom h

theorem nC_tensorIso {ι : Type*} [Finite ι] (X : ι → A.N.Obj) :
    B.nC.mapIso (F.N.tensorIso X) = F.C.tensorIso (fun i => A.nC.obj (X i)) :=
  F.nC_packIso _

variable {X Y : A.N.Obj} {x y : B.N.Obj}

theorem nbLink_unit_fiber :
    (F.nbLink F.N.unitLink).fiber = F.G.unitLink := rfl

theorem nbLink_tens_fiber (l : F.N.Link X x) (m : F.N.Link Y y) :
    (F.nbLink (l.tens m)).fiber = (F.nbLink l).fiber.tens (F.nbLink m).fiber := rfl

theorem nbLink_pack_fiber {n : ℕ} {X : Fin n → A.N.Obj} {x : Fin n → B.N.Obj}
    (l : ∀ i, F.N.Link (X i) (x i)) :
    (F.nbLink (AddFun.Link.pack l)).fiber =
      AddFun.Link.pack (fun i => (F.nbLink (l i)).fiber) := by
  apply AddFun.Link.ext
  apply Iso.ext_hom
  change B.nG.map (AddFun.Link.pack l).iso.hom = _
  rw [AddFun.Link.pack_iso_hom, AddFun.Link.pack_iso_hom, B.nG.map_comp, B.nG_map_pack]
  have h : B.nG.map (F.N.packIso X).hom = _ := congrArg Iso.hom (F.nG_packIso X)
  rw [h]
  rfl

theorem nbLink_tensor_fiber {ι : Type*} [Finite ι] {X : ι → A.N.Obj} {x : ι → B.N.Obj}
    (l : ∀ i, F.N.Link (X i) (x i)) :
    (F.nbLink (AddFun.Link.tensor l)).fiber =
      AddFun.Link.tensor (fun i => (F.nbLink (l i)).fiber) :=
  F.nbLink_pack_fiber _

theorem nbLink_unit : F.nbLink F.N.unitLink = F.unitLink :=
  Link.ext_fiber F.nbLink_unit_fiber

theorem nbLink_tens (l : F.N.Link X x) (m : F.N.Link Y y) :
    F.nbLink (l.tens m) = (F.nbLink l).tens (F.nbLink m) :=
  Link.ext_fiber (F.nbLink_tens_fiber l m)

theorem nbLink_pack {n : ℕ} {X : Fin n → A.N.Obj} {x : Fin n → B.N.Obj}
    (l : ∀ i, F.N.Link (X i) (x i)) :
    F.nbLink (AddFun.Link.pack l) = Link.pack (fun i => F.nbLink (l i)) :=
  Link.ext_fiber (F.nbLink_pack_fiber l)

theorem nbLink_tensor {ι : Type*} [Finite ι] {X : ι → A.N.Obj} {x : ι → B.N.Obj}
    (l : ∀ i, F.N.Link (X i) (x i)) :
    F.nbLink (AddFun.Link.tensor l) = Link.tensor (fun i => F.nbLink (l i)) :=
  Link.ext_fiber (F.nbLink_tensor_fiber l)

variable {D : AC} [D.Tensor] [D.Ntensor]

theorem monoidal_nComp (G : Map B D) (F : Map A B)
    [F.PresNeutral] [G.PresNeutral] [F.Monoidal] [G.Monoidal] :
    (G.nComp F).IsMonoidal where
  tens X Y := ⟨D.nG.injective_map
    (AddFun.TCompatible.refl (G.G.comp F.G) |>.tens (A.nG.obj X) (A.nG.obj Y)).w⟩
  unit := ⟨D.nG.injective_map (AddFun.TCompatible.refl (G.G.comp F.G)).unit.w⟩

theorem monoidal_N_id (A : AC) [A.Tensor] [A.Ntensor] :
    (inferInstance : (id A).N.Monoidal) = (inferInstance : (AddFun.id A.N).Monoidal) :=
  rfl

end OAI.NumberTheory.BSD.AC.Map
