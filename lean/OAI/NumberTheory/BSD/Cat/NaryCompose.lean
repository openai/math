module
public import OAI.NumberTheory.BSD.Cat.NaryLink
public import OAI.NumberTheory.BSD.Cat.Link

/-!
# N-ary tensor compatibility: composition and transformations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj

variable {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]
variable {n : ℕ} {ι : Type*} [Finite ι]

section
variable (F : AddFun C D) [F.Monoidal]

theorem foldIso_zero_hom (X : Fin 0 → C.Obj) : (F.foldIso X).hom = F.unitIso.hom := rfl

theorem foldIso_succ_hom (X : Fin (n+1) → C.Obj) :
    (F.foldIso X).hom =
      (F.obj (X 0)).id ⊗ₕ (F.foldIso (fun i => X i.succ)).hom ∘ₒ
        (F.tensIso _ _).hom :=
  rfl

theorem packIso_hom (X : Fin n → C.Obj) :
    (F.packIso X).hom =
      (packFoldIso (fun i => F.obj (X i))).hom ∘ₒ (F.foldIso X).hom ∘ₒ
        F.map (packFoldIso X).symm.hom :=
  rfl

variable (G : AddFun D E) [G.Monoidal]

private theorem stepComp {X Y : C.Obj} {Z : D.Obj} {W : E.Obj}
    (f : F.obj Y ⟶ₒ Z) (g : G.obj Z ⟶ₒ W) :
    ((G.comp F).obj X).id ⊗ₕ (g ∘ₒ G.map f) ∘ₒ ((G.comp F).tensIso X Y).hom =
    ((G.obj (F.obj X)).id ⊗ₕ g ∘ₒ (G.tensIso _ _).hom) ∘ₒ
      G.map ((F.obj X).id ⊗ₕ f ∘ₒ (F.tensIso X Y).hom) := by
  rw [comp_tensIso_hom, G.map_comp, Hom.assoc, tensIso_nat_assoc,
    Hom.tens_comp_tens_assoc, G.map_id, Hom.id_comp]
  rfl

theorem comp_foldIso_hom (X : Fin n → C.Obj) :
    ((G.comp F).foldIso X).hom =
      (G.foldIso (fun i => F.obj (X i))).hom ∘ₒ G.map (F.foldIso X).hom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldIso_succ_hom, ih]
    exact stepComp F G (X := X 0) (F.foldIso (fun i => X i.succ)).hom
      (G.foldIso (fun i => F.obj (X i.succ))).hom

omit [D.Tensor] in
private theorem kill {X Y Z : D.Obj} (e : X ≅ₒ Y) (f : Z ⟶ₒ X) :
    e.symm.hom ∘ₒ e.hom ∘ₒ f = f := by rw [← Hom.assoc, e.symm_hom_comp, Hom.id_comp]

theorem comp_packIso_hom (X : Fin n → C.Obj) :
    ((G.comp F).packIso X).hom =
      (G.packIso (fun i => F.obj (X i))).hom ∘ₒ G.map (F.packIso X).hom := by
  simp only [packIso_hom, comp_foldIso_hom, Hom.assoc]
  rw [← G.map_comp, kill, G.map_comp]
  rfl

theorem comp_tensorIso_hom (X : ι → C.Obj) :
    ((G.comp F).tensorIso X).hom =
      (G.tensorIso (fun i => F.obj (X i))).hom ∘ₒ G.map (F.tensorIso X).hom :=
  comp_packIso_hom F G _

theorem id_foldIso_hom (X : Fin n → C.Obj) :
    ((id C).foldIso X).hom = (fold X).id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldIso_succ_hom, ih]
    exact id_tens_id (X 0) (fold fun i => X i.succ)

theorem id_packIso_hom (X : Fin n → C.Obj) :
    ((id C).packIso X).hom = (pack X).id := by
  rw [packIso_hom, id_foldIso_hom]
  exact (packFoldIso X).hom_symm_comp

theorem id_tensorIso_hom (X : ι → C.Obj) :
    ((id C).tensorIso X).hom = (tensor X).id :=
  id_packIso_hom _

end

namespace TCompatible

variable {F G : AddFun C D} [F.Monoidal] [G.Monoidal] {u : ∀ X, F.obj X ⟶ₒ G.obj X}

theorem fold (hu : TCompatible F G u) (X : Fin n → C.Obj) :
    Sq (u (fold X)) (Hom.fold (fun i => u (X i))) (F.foldIso X).hom (G.foldIso X).hom := by
  induction n with
  | zero => exact hu.unit
  | succ n ih =>
    exact (hu.tens (X 0) (Obj.fold (fun i => X i.succ))).horiz
      ((Sq.hid (u (X 0))).tens (ih (fun i => X i.succ)))

theorem pack (hu : TCompatible F G u)
    (hnat : ∀ {X Y} (f : X ⟶ₒ Y), Sq (u X) (u Y) (F.map f) (G.map f))
    (X : Fin n → C.Obj) :
    Sq (u (pack X)) (Hom.pack (fun i => u (X i))) (F.packIso X).hom (G.packIso X).hom :=
  ((hnat (packFoldIso X).symm.hom).horiz (hu.fold X)).horiz (packFoldIso_sq _).flip

theorem tensor (hu : TCompatible F G u)
    (hnat : ∀ {X Y} (f : X ⟶ₒ Y), Sq (u X) (u Y) (F.map f) (G.map f))
    (X : ι → C.Obj) :
    Sq (u (tensor X)) (Hom.tensor (fun i => u (X i))) (F.tensorIso X).hom (G.tensorIso X).hom :=
  hu.pack hnat _

end TCompatible

namespace Link

variable {F F' : AddFun C D} {G : AddFun D E} [F.Monoidal] [F'.Monoidal] [G.Monoidal]

section
variable {X : Fin n → C.Obj} {x : Fin n → D.Obj} {y : Fin n → E.Obj}

theorem comp_pack (b : ∀ i, G.Link (x i) (y i)) (a : ∀ i, F.Link (X i) (x i)) :
    (pack b).comp (pack a) = pack (fun i => (b i).comp (a i)) := by
  apply Link.ext
  apply Iso.ext_hom
  simp only [comp_iso, Iso.trans_hom, AddFun.mapIso_hom, pack_iso_hom, comp_packIso_hom,
    G.map_comp, Hom.assoc]
  rw [(G.packIso_sq _).w_assoc, Hom.pack_comp, Hom.assoc]

theorem pull_pack (a : ∀ i, F.Link (X i) (x i))
    (e : F'.NatIso F) (he : e.IsMonoidal) :
    (pack a).pull e = pack (fun i => (a i).pull e) := by
  apply Link.ext
  apply Iso.ext_hom
  simp only [pull, Iso.trans_hom, pack_iso_hom, Hom.assoc]
  rw [← (TCompatible.pack he e.sq X).w, Hom.pack_comp, Hom.assoc]

theorem pack_idLink (X : Fin n → C.Obj) :
    pack (fun i => id (X i)) = id (Obj.pack X) := by
  apply Link.ext
  apply Iso.ext_hom
  rw [pack_iso_hom, id_packIso_hom]
  exact pack_id X

theorem comp_fold (b : ∀ i, G.Link (x i) (y i)) (a : ∀ i, F.Link (X i) (x i)) :
    (fold b).comp (fold a) = fold (fun i => (b i).comp (a i)) := by
  apply Link.ext
  apply Iso.ext_hom
  simp only [comp_iso, Iso.trans_hom, AddFun.mapIso_hom, fold_iso_hom, comp_foldIso_hom,
    G.map_comp, Hom.assoc]
  rw [(G.foldIso_sq _).w_assoc, Hom.fold_comp, Hom.assoc]

theorem pull_fold (a : ∀ i, F.Link (X i) (x i))
    (e : F'.NatIso F) (he : e.IsMonoidal) :
    (fold a).pull e = fold (fun i => (a i).pull e) := by
  apply Link.ext
  apply Iso.ext_hom
  simp only [pull, Iso.trans_hom, fold_iso_hom, Hom.assoc]
  rw [← (TCompatible.fold he X).w, Hom.fold_comp, Hom.assoc]

theorem fold_idLink (X : Fin n → C.Obj) :
    fold (fun i => id (X i)) = id (Obj.fold X) := by
  apply Link.ext
  apply Iso.ext_hom
  rw [fold_iso_hom, id_foldIso_hom]
  exact fold_id X

end

open BSD.Cat

variable {X : ι → C.Obj} {x : ι → D.Obj} {y : ι → E.Obj}

theorem comp_tensor (b : ∀ i, G.Link (x i) (y i)) (a : ∀ i, F.Link (X i) (x i)) :
    (tensor b).comp (tensor a) = tensor (fun i => (b i).comp (a i)) :=
  comp_pack (fun i => b (enumFin ι i)) (fun i => a (enumFin ι i))

theorem pull_tensor (a : ∀ i, F.Link (X i) (x i))
    (e : F'.NatIso F) (he : e.IsMonoidal) :
    (tensor a).pull e = tensor (fun i => (a i).pull e) :=
  pull_pack (fun i => a (enumFin ι i)) e he

theorem tensor_idLink (X : ι → C.Obj) :
    tensor (fun i => id (X i)) = id (Obj.tensor X) :=
  pack_idLink (fun i => X (enumFin ι i))

end Link
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
