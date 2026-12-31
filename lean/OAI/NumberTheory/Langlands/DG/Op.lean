module

public import OAI.NumberTheory.Langlands.DG.Cat
public import OAI.NumberTheory.Langlands.DG.Grading

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits

namespace DGCat

variable (C : DGCat)

structure OpObj where
  un : C.Obj

def opComp {X Y Z : C.Obj} :
    C.hom Z Y →ₗ[ℚ] C.hom Y X →ₗ[ℚ] C.hom Z X :=
  Gr.lift fun j => (((C.comp.comp ((C.hom Y X).signs j)).flip).comp
    ((C.hom Z Y).piece j).subtype)

theorem opComp_eq {X Y Z : C.Obj} {g : C.hom Z Y} {f : C.hom Y X} {j i}
    (hg : Deg j g) (hf : Deg i f) :
    C.opComp g f = sign (j*i) • C.comp f g := by
  rw [opComp, Gr.lift_apply _ hg]
  change C.comp ((C.hom Y X).signs j f) g = _
  rw [Gr.signs_apply _ hf, map_smul, LinearMap.smul_apply]

@[instance_reducible]
def op : DGCat where
  Obj := C.OpObj
  hom X Y := C.hom Y.un X.un
  id X := C.id X.un
  comp := C.opComp
  id_deg X := C.id_deg X.un
  d_id X := C.d_id X.un
  comp_deg hg hf := by
    rw [C.opComp_eq hg hf, add_comm]
    exact (C.comp_deg hf hg).smul _
  d_comp {X Y Z j g} f hg := by
    induction f using Gr.induction with
    | pure i f hf =>
      rw [C.opComp_eq hg hf, C.opComp_eq hg.d hf, C.opComp_eq hg hf.d, map_smul,
        C.d_comp _ hf, smul_add, smul_smul, add_mul, one_mul, mul_add, mul_one,
        sign_add, sign_add, smul_smul, mul_left_comm, sign_sq, mul_one, add_comm]
    | add f f' hf hf' =>
      simp only [map_add, hf, hf', smul_add]
      exact add_add_add_comm ..
  id_comp f := by
    induction f using Gr.induction with
    | pure _ f hf => rw [C.opComp_eq (C.id_deg _) hf]; simp
    | add f f' hf hf' => rw [map_add, hf, hf']
  comp_id f := by
    induction f using Gr.induction with
    | pure _ f hf => rw [C.opComp_eq hf (C.id_deg _)]; simp
    | add f f' hf hf' => rw [map_add, LinearMap.add_apply, hf, hf']
  assoc h g f := by
    induction h using Gr.induction with
    | add _ _ h h' => simp [h,h']
    | pure k h hh =>
      induction g using Gr.induction with
      | add _ _ i i' => simp [i,i']
      | pure j g hg =>
        induction f using Gr.induction with
        | add _ _ i i' => simp [i,i']
        | pure i f hf =>
          rw [C.opComp_eq hh hg, C.opComp_eq hg hf, map_smul, LinearMap.smul_apply, map_smul,
            C.opComp_eq (C.comp_deg hg hh) hf, C.opComp_eq hh (C.comp_deg hf hg), C.assoc,
            smul_smul, smul_smul, ← sign_add, ← sign_add, add_mul, mul_add,
            add_left_comm, add_comm (k*j)]

abbrev Obj.op {C : DGCat} (X : C.Obj) : C.op.Obj := ⟨X⟩

abbrev Obj.unop {C : DGCat} (X : C.op.Obj) : C.Obj := X.un

theorem op_comp {X Y Z : C.op.Obj} {g : C.op.hom Y Z} {f : C.op.hom X Y} {j i}
    (hg : Deg j g) (hf : Deg i f) :
    C.op.comp g f = sign (j*i) • C.comp (X := Z.unop) (Y := Y.unop) (Z := X.unop) f g :=
  C.opComp_eq hg hf

def opHom {X Y : C.Obj} (f : X ⟶ Y) : Y.op ⟶ X.op := f
def unopHom {X Y : C.op.Obj} (f : X ⟶ Y) : Y.unop ⟶ X.unop := f

@[simp] theorem opHom_unopHom {X Y : C.op.Obj} (f : X ⟶ Y) : C.opHom (C.unopHom f) = f := rfl

@[simp] theorem unopHom_opHom {X Y : C.Obj} (f : X ⟶ Y) : C.unopHom (C.opHom f) = f := rfl

@[simp] theorem opHom_id (X) : C.opHom (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem unopHom_id (X) : C.unopHom (𝟙 X) = 𝟙 _ := rfl

@[simp] theorem opHom_zero (X Y) : C.opHom (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem unopHom_zero (X Y) : C.unopHom (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem unopHom_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    C.unopHom (f ≫ g) = C.unopHom g ≫ C.unopHom f := by
  obtain ⟨f,rfl⟩ := C.op.π_surjective f
  obtain ⟨g,rfl⟩ := C.op.π_surjective g
  change C.π (X := Z.unop) (Y := X.unop) (C.op.zcomp g f) =
    C.π (C.zcomp (Y := Y.unop) f g)
  apply congrArg _
  apply Subtype.ext
  change C.op.comp _ _ = _
  rw [C.op_comp g.property.1 f.property.1, zero_mul, sign_zero, one_smul]
  rfl

@[simp] theorem opHom_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    C.opHom (f ≫ g) = C.opHom g ≫ C.opHom f :=
  (C.unopHom_comp (C.opHom g) (C.opHom f)).symm

def opIso {X Y : C.Obj} (e : X ≅ Y) : Y.op ≅ X.op where
  hom := C.opHom e.hom
  inv := C.opHom e.inv
  hom_inv_id := by rw [← C.opHom_comp, e.inv_hom_id, opHom_id]
  inv_hom_id := by rw [← C.opHom_comp, e.hom_inv_id, opHom_id]

def unopIso {X Y : C.op.Obj} (e : X ≅ Y) : Y.unop ≅ X.unop where
  hom := C.unopHom e.hom
  inv := C.unopHom e.inv
  hom_inv_id := by rw [← C.unopHom_comp, e.inv_hom_id, unopHom_id]
  inv_hom_id := by rw [← C.unopHom_comp, e.hom_inv_id, unopHom_id]

def opop : Strict C C.op.op where
  obj X := X.op.op
  map := .id _
  map_id _ := rfl
  map_comp {X Y Z} g f := by
    change C.comp g f = C.op.op.comp (X := X.op.op) (Y := Y.op.op) (Z := Z.op.op) g f
    induction g using Gr.induction with
    | add _ _ h h' => simp [h,h']
    | pure j g hg =>
      induction f using Gr.induction with
      | add _ _ h h' => simp [h,h']
      | pure i f hf =>
        rw [C.op.op_comp (X := X.op.op) (Y := Y.op.op) (Z := Z.op.op) hg hf,
          C.op_comp (X := Z.op) (Y := Y.op) (Z := X.op) hf hg, smul_smul,
          mul_comm i j, sign_sq, one_smul]

def unopop : Strict C.op.op C where
  obj X := X.unop.unop
  map := .id _
  map_id _ := rfl
  map_comp {X Y T} g f :=
    (C.opop.map_comp (X := X.unop.unop) (Y := Y.unop.unop) (T := T.unop.unop) g f).symm

end DGCat

variable {C D : DGCat}

@[instance_reducible]
def Strict.op (F : Strict C D) : Strict C.op D.op where
  obj X := (F.obj X.unop).op
  map {X Y} := F.map (X := Y.unop) (Y := X.unop)
  map_id X := F.map_id X.unop
  map_comp {X Y Z} g f := by
    induction g using Gr.induction with
    | add _ _ h h' => simp [h,h']
    | pure j g hg =>
      induction f using Gr.induction with
      | add _ _ h h' => simp [h,h']
      | pure i f hf =>
        rw [C.op_comp hg hf, map_smul, F.map_comp, D.op_comp]
        · exact F.map.deg (show Deg j (g : C.hom Z.unop Y.unop) from hg)
        · exact F.map.deg (show Deg i (f : C.hom Y.unop X.unop) from hf)

end OAI.NumberTheory.Langlands.DG
