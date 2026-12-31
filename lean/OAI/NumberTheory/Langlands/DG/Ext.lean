module

public import OAI.NumberTheory.Langlands.DG.Ch.Cup

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory

abbrev Ext (C : DGCat) (X Y : C.Obj) (n : ℤ) := (C.hom X Y).H n

def cup (C : DGCat) (X Y Z : C.Obj) : Ch.Cup (C.hom Y Z) (C.hom X Y) (C.hom X Z) where
  act := C.comp
  deg := C.comp_deg
  d ha b := C.d_comp b ha

def asExt (C : DGCat) {X Y} (f : X ⟶ Y) : C.Ext X Y 0 := f

namespace Ext

variable {C : DGCat} {W X Y Z : C.Obj} {m n k : ℤ}

def hom (f : C.Ext X Y 0) : X ⟶ Y := f

/-- Composition in reading order; degree constraint in reverse order. -/
def comp (f : C.Ext X Y m) (g : C.Ext Y Z n) (e : n+m=k) : C.Ext X Z k :=
  (C.cup X Y Z).mul e g f

def pre (g : C.Ext Y Z n) (f : X ⟶ Y) : C.Ext X Z n :=
  (C.asExt f).comp g (add_zero _)

def post (f : C.Ext X Y m) (g : Y ⟶ Z) : C.Ext X Z m :=
  f.comp (C.asExt g) (zero_add _)

def mk (f : (C.hom X Y).cycles m) : C.Ext X Y m := (C.hom _ _).π m f

theorem mk_surj : Function.Surjective (mk (C := C) (X := X) (Y := Y) (m := m)) :=
  Ch.π_surjective _ _

theorem mk_eq {f g : (C.hom X Y).cycles m} (h : f.1 = g.1) : mk f = mk g :=
  congrArg _ (Subtype.ext h)

theorem comp_mk (f : (C.hom X Y).cycles m) (g : (C.hom Y Z).cycles n) (e : n+m=k) :
    (mk f).comp (mk g) e = mk ((C.cup X Y Z).onZ e g f) := rfl

theorem id_comp (f : C.Ext X Y m) :
    (C.asExt (𝟙 X)).comp f (add_zero _) = f := by
  obtain ⟨f,rfl⟩ := mk_surj f
  change (mk (C.zid X)).comp _ _ = _
  rw [comp_mk]
  exact mk_eq (C.comp_id _)

theorem comp_id (f : C.Ext X Y m) :
    f.comp (C.asExt (𝟙 Y)) (zero_add _) = f := by
  obtain ⟨f,rfl⟩ := mk_surj f
  change (mk f).comp (mk (C.zid Y)) _ = _
  rw [comp_mk]
  exact mk_eq (C.id_comp _)

theorem assoc {p l r : ℤ} (f : C.Ext W X m) (g : C.Ext X Y n) (h : C.Ext Y Z p)
    (e : p+n=r) (a : n+m=l) (b : p+l=k) :
    (f.comp g a).comp h b = f.comp (g.comp h e) (by omega) := by
  obtain ⟨f,rfl⟩ := mk_surj f
  obtain ⟨g,rfl⟩ := mk_surj g
  obtain ⟨h,rfl⟩ := mk_surj h
  rw [comp_mk,comp_mk,comp_mk,comp_mk]
  exact mk_eq (C.assoc h.1 g.1 f.1).symm

theorem comp_smul (f : C.Ext X Y m) (g : C.Ext Y Z n) (q : ℚ) (e : n+m=k) :
    f.comp (q • g) e = q • f.comp g e :=
  map_smul (((C.cup X Y Z).mul e).flip f) q g

theorem smul_comp (f : C.Ext X Y m) (g : C.Ext Y Z n) (q : ℚ) (e : n+m=k) :
    comp (q • f) g e = q • f.comp g e :=
  map_smul ((C.cup X Y Z).mul e g) q f

theorem of_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    C.asExt (f ≫ g) = (C.asExt f).comp (C.asExt g) (zero_add 0) := by
  obtain ⟨f,rfl⟩ := C.π_surjective f
  obtain ⟨g,rfl⟩ := C.π_surjective g
  rfl

theorem hom_comp (f : C.Ext X Y 0) (g : C.Ext Y Z 0) :
    (f.comp g (zero_add 0)).hom = f.hom ≫ g.hom := (of_comp f.hom g.hom).symm

theorem pre_post (g : C.Ext X Y m) (f : W ⟶ X) (h : Y ⟶ Z) :
    (g.pre f).post h = (g.post h).pre f :=
  assoc _ _ _ (zero_add m) _ _

theorem pre_comp (h : C.Ext Y Z m) (f : W ⟶ X) (g : X ⟶ Y) :
    h.pre (f ≫ g) = (h.pre g).pre f := by
  rw [pre, of_comp]
  exact assoc _ _ _ (add_zero m) _ _

theorem post_comp (f : C.Ext W X m) (g : X ⟶ Y) (h : Y ⟶ Z) :
    f.post (g ≫ h) = (f.post g).post h := by
  rw [post, of_comp]
  exact (assoc _ _ _ rfl _ _).symm

theorem pre_id (f : C.Ext X Y m) : f.pre (𝟙 X) = f := id_comp f
theorem post_id (f : C.Ext X Y m) : f.post (𝟙 Y) = f := comp_id f

end Ext
end DGCat

namespace Strict

open CategoryTheory DGCat

variable {C D : DGCat} (F : Strict C D) {X Y Z : C.Obj} {m n k : ℤ}

def extLin : C.Ext X Y m →ₗ[ℚ] D.Ext (F.obj X) (F.obj Y) m := F.map.homology _

def extMap (f : C.Ext X Y m) : D.Ext (F.obj X) (F.obj Y) m := F.extLin f

theorem extMap_mk (f : (C.hom X Y).cycles m) :
    F.extMap (Ext.mk f) = Ext.mk (F.map.cycles _ f) := rfl

theorem extMap_comp (f : C.Ext X Y m) (g : C.Ext Y Z n) (e : n+m=k) :
    F.extMap (f.comp g e) = (F.extMap f).comp (F.extMap g) e := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  obtain ⟨g,rfl⟩ := Ext.mk_surj g
  rw [Ext.comp_mk, extMap_mk, extMap_mk, extMap_mk, Ext.comp_mk]
  exact Ext.mk_eq (F.map_comp g.1 f.1)

theorem extMap_as (f : X ⟶ Y) :
    F.extMap (C.asExt f) = D.asExt (F.h.map f) := by
  obtain ⟨f,rfl⟩ := C.π_surjective f
  rfl

theorem extMap_hom (f : C.Ext X Y 0) :
    (F.extMap f).hom = F.h.map f.hom := F.extMap_as _

theorem extMap_pre (g : C.Ext Y Z m) (f : X ⟶ Y) :
    F.extMap (g.pre f) = (F.extMap g).pre (F.h.map f) := by
  rw [Ext.pre, extMap_comp, extMap_as]
  rfl

theorem extMap_post (f : C.Ext X Y m) (g : Y ⟶ Z) :
    F.extMap (f.post g) = (F.extMap f).post (F.h.map g) := by
  rw [Ext.post, extMap_comp, extMap_as]
  rfl

end Strict
end OAI.NumberTheory.Langlands.DG
