module
public import OAI.NumberTheory.BSD.Cat.SMC

/-!
# Composition of symmetric monoidal functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat.SMC.Fun
open Obj

variable {C D E : SMC}

@[implicit_reducible] def identity (C : SMC) : C.Fun C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible] def comp (G : D.Fun E) (F : C.Fun D) : C.Fun E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [map_id, map_id]
  map_comp g f := by rw [map_comp, map_comp]

theorem identity_obj (X : C.Obj) : (identity C).obj X = X := rfl
theorem identity_map {X Y : C.Obj} (f : X ⟶ˢ Y) : (identity C).map f = f := rfl
theorem comp_obj (G : D.Fun E) (F : C.Fun D) (X : C.Obj) :
    (G.comp F).obj X = G.obj (F.obj X) := rfl
theorem comp_map (G : D.Fun E) (F : C.Fun D) {X Y : C.Obj} (f : X ⟶ˢ Y) :
    (G.comp F).map f = G.map (F.map f) := rfl

variable [C.Tensor] [D.Tensor] [E.Tensor] {n : ℕ} {ι : Type*} [Finite ι]

instance : (identity C).Monoidal where
  tens X Y := Iso.refl _
  unit := Iso.refl _
  naturality _ _ := by simp [identity]
  assoc _ _ _ := by simp [identity]
  braid _ _ := by simp [identity]
  unitLeft _ := by simp [identity]
  unitRight _ := by simp [identity]

theorem identity_tensIso (X Y : C.Obj) :
    (identity C).tensIso X Y = Iso.refl (X ⊗ˢ Y) := rfl
theorem identity_unitIso :
    (identity C).unitIso = Iso.refl C.unit := rfl

theorem identity_foldIso (X : Fin n → C.Obj) :
    (identity C).foldIso X = Iso.refl (fold X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      apply Iso.ext
      let Y := fun i : Fin n => X i.succ
      suffices (X 0).id ⊗ʰ ((identity C).foldIso Y).hom ∘ˢ (X 0 ⊗ˢ fold Y).id =
          (X 0 ⊗ˢ fold Y).id from this
      rw [ih, Hom.comp_id]
      exact id_tens_id _ _

theorem identity_packIso (X : Fin n → C.Obj) :
    (identity C).packIso X = Iso.refl (pack X) := by
  rw [packIso, identity_foldIso]
  apply Iso.ext
  simp [identity, mapIso]

theorem identity_tensorIso (X : ι → C.Obj) :
    (identity C).tensorIso X = Iso.refl (tensor X) :=
  identity_packIso _

variable (G : D.Fun E) (F : C.Fun D) [G.Monoidal] [F.Monoidal]

/-- Factoring a comparison through intermediate tensors. -/
theorem tensIso_combo
    {X Y X' Y' V : D.Obj} {X'' Y'' : E.Obj}
    (f : X ⟶ˢ X') (f' : G.obj X' ⟶ˢ X'')
    (g : Y ⟶ˢ Y') (g' : G.obj Y' ⟶ˢ Y'')
    (h : V ⟶ˢ X ⊗ˢ Y) :
    (f' ∘ˢ G.map f) ⊗ʰ (g' ∘ˢ G.map g) ∘ˢ (G.tensIso X Y).hom ∘ˢ G.map h =
      f' ⊗ʰ g' ∘ˢ (G.tensIso X' Y').hom ∘ˢ G.map (f ⊗ʰ g ∘ˢ h) := by
  rw [Hom.tens_comp, Hom.assoc, ← Hom.assoc _ (G.tensIso X Y).hom,
    ← G.tensIso_nat, Hom.assoc, G.map_comp]

theorem tensIso_combo_l
    {X Y Y' V : D.Obj} {Y'' : E.Obj}
    (g : Y ⟶ˢ Y') (g' : G.obj Y' ⟶ˢ Y'')
    (h : V ⟶ˢ X ⊗ˢ Y) :
    (G.obj X).id ⊗ʰ (g' ∘ˢ G.map g) ∘ˢ (G.tensIso X Y).hom ∘ˢ G.map h =
      (G.obj X).id ⊗ʰ g' ∘ˢ (G.tensIso X Y').hom ∘ˢ G.map (X.id ⊗ʰ g ∘ˢ h) := by
  simpa only [G.map_id, Hom.id_comp] using G.tensIso_combo X.id (G.obj X).id g g' h

theorem tensIso_combo_r
    {X X' Y V : D.Obj} {X'' : E.Obj}
    (f : X ⟶ˢ X') (f' : G.obj X' ⟶ˢ X'')
    (h : V ⟶ˢ X ⊗ˢ Y) :
    (f' ∘ˢ G.map f) ⊗ʰ (G.obj Y).id ∘ˢ (G.tensIso X Y).hom ∘ˢ G.map h =
      f' ⊗ʰ (G.obj Y).id ∘ˢ (G.tensIso X' Y).hom ∘ˢ G.map (f ⊗ʰ Y.id ∘ˢ h) := by
  simpa only [G.map_id, Hom.id_comp] using G.tensIso_combo f f' Y.id (G.obj Y).id h

omit [D.Tensor] [E.Tensor] [G.Monoidal] in
private theorem mapIso_hom' {X Y : D.Obj} (e : X ≅ˢ Y) :
    (G.mapIso e).hom = G.map e.hom := rfl

instance instMonoidalComp : (G.comp F).Monoidal where
  tens X Y := (G.mapIso (F.tensIso X Y)).trans (G.tensIso _ _)
  unit := (G.mapIso F.unitIso).trans G.unitIso
  naturality f g := by
    simp only [comp, Iso.trans_hom, mapIso_hom']
    rw [Hom.assoc, ← G.map_comp, F.tensIso_nat, G.map_comp, ← Hom.assoc, G.tensIso_nat, Hom.assoc]
  assoc X Y Z := by
    simp only [comp, Iso.trans_hom, mapIso_hom']
    rw [Hom.assoc, ← G.map_comp, G.tensIso_combo_l, G.tensIso_combo_r]
    unfold tensIso
    rw [Monoidal.assoc (F := F), G.map_comp]
    rw [← Hom.assoc _ (G.map _), ← Hom.assoc, Monoidal.assoc (F := G)]
    simp only [Hom.assoc]
  braid X Y := by
    simp only [comp, Iso.trans_hom, mapIso_hom', tensIso]
    rw [Hom.assoc, ← G.map_comp, Monoidal.braid (F := F), G.map_comp, ← Hom.assoc,
      Monoidal.braid (F := G), Hom.assoc]
  unitLeft X := by
    simp only [comp, Iso.trans_hom, mapIso_hom']
    rw [G.tensIso_combo_r]
    unfold tensIso unitIso
    rw [Monoidal.unitLeft (F := F), G.map_comp, Monoidal.unitLeft (F := G)]
    simp only [Hom.assoc]
  unitRight X := by
    simp only [comp, Iso.trans_hom, mapIso_hom']
    rw [G.tensIso_combo_l]
    unfold tensIso unitIso
    rw [Monoidal.unitRight (F := F), G.map_comp, Monoidal.unitRight (F := G)]
    simp only [Hom.assoc]

theorem comp_tensIso (X Y : C.Obj) :
    (G.comp F).tensIso X Y = (G.mapIso (F.tensIso X Y)).trans (G.tensIso _ _) := rfl

theorem comp_unitIso :
    (G.comp F).unitIso = (G.mapIso F.unitIso).trans G.unitIso := rfl

theorem comp_foldIso (X : Fin n → C.Obj) :
    (G.comp F).foldIso X =
      (G.mapIso (F.foldIso X)).trans (G.foldIso fun i => F.obj (X i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let Y := fun i : Fin n => X i.succ
      suffices ((G.comp F).tensIso (X 0) (fold Y)).trans
          ((Iso.refl _).tens ((G.comp F).foldIso Y)) =
          (G.mapIso ((F.tensIso (X 0) (fold Y)).trans
            ((Iso.refl _).tens (F.foldIso Y)))).trans
          ((G.tensIso (F.obj (X 0)) (fold fun i => F.obj (Y i))).trans
            ((Iso.refl _).tens (G.foldIso fun i => F.obj (Y i)))) from this
      rw [ih, comp_tensIso]
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.tens_hom, Iso.refl_hom, mapIso_hom', Hom.assoc]
      exact G.tensIso_combo_l _ _ _

theorem comp_packIso (X : Fin n → C.Obj) :
    (G.comp F).packIso X =
      (G.mapIso (F.packIso X)).trans (G.packIso fun i => F.obj (X i)) := by
  apply Iso.ext
  simp only [packIso, comp_foldIso, mapIso_hom', Iso.trans_hom, Iso.symm_hom, comp_map, Hom.assoc,
    ← G.map_comp]
  rw [Iso.inv_hom_assoc]
  rfl

theorem comp_tensorIso (X : ι → C.Obj) :
    (G.comp F).tensorIso X =
      (G.mapIso (F.tensorIso X)).trans (G.tensorIso fun i => F.obj (X i)) :=
  comp_packIso _ _ _

end OAI.NumberTheory.BSD.Cat.SMC.Fun
