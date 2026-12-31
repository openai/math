module

public import OAI.NumberTheory.Langlands.DG.Ext
public import OAI.NumberTheory.Langlands.DG.DGCat.Obj.FirstBoundary
public import OAI.NumberTheory.Langlands.DG.AtV

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace DGCat.Ext

variable {C : DGCat} {X Y : C.Obj} {m : ℤ}

theorem mk_homotopic {f g : (C.hom X Y).cycles m} (h : Homotopic f.1 g.1) :
    mk f = mk g := (Ch.π_eq_homotopic _ _).mpr h

theorem mk_smul (f : (C.hom X Y).cycles m) (q : ℚ) :
    mk (q • f) = q • mk f := map_smul (Ch.π _ _) _ _

def atE {K : Shape} {f g : Diag K C} (p : (K ⤇ C).Ext f g m) (i : K.Obj) :
    C.Ext (f.ob i) (g.ob i) m := (vert C i).extMap p

theorem atE_as {K : Shape} {f g : Diag K C} (p : f ⟶ g) (i : K.Obj) :
    ((K ⤇ C).asExt p).atE i = C.asExt (atV p i) :=
  (vert C i).extMap_as p

end DGCat.Ext

namespace DGCat.Obj

variable {C : DGCat.{0}} {D : DGCat} (F : Enh C D) {X Y Z : C.Obj} {m n k : ℤ}

def extLin : C.Ext X Y m →ₗ[ℚ] D.Ext (F.ob X) (F.ob Y) m := F.first.homology _

def extMap (f : C.Ext X Y m) : D.Ext (F.ob X) (F.ob Y) m := F.extLin f

theorem extMap_mk (f : (C.hom X Y).cycles m) :
    F.extMap (Ext.mk f) = Ext.mk (F.first.cycles _ f) := rfl

theorem extMap_comp (f : C.Ext X Y m) (g : C.Ext Y Z n) (e : n+m=k) :
    F.extMap (f.comp g e) = (F.extMap f).comp (F.extMap g) e := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  obtain ⟨g,rfl⟩ := Ext.mk_surj g
  rw [Ext.comp_mk, extMap_mk, extMap_mk, extMap_mk, Ext.comp_mk]
  exact Ext.mk_homotopic (F.first_comp g.2.1 g.2.2 f.2.2)

theorem extMap_as (f : X ⟶ Y) : F.extMap (C.asExt f) = D.asExt (F.h.map f) := rfl
theorem extMap_hom (f : C.Ext X Y 0) : (F.extMap f).hom = F.h.map f.hom := rfl

theorem comp_extMap {B : DGCat.{0}} (G : Enh B C) {U V} (f : B.Ext U V m) :
    (F.comp G).extMap f = F.extMap (G.extMap f) := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  rw [extMap_mk,extMap_mk,extMap_mk]
  exact Ext.mk_eq (F.comp_first G f.1)

theorem post_extMap {E : DGCat} (G : Strict D E) (f : C.Ext X Y m) :
    ((G.post C.bar).obj F).extMap f = G.extMap (F.extMap f) := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  rfl

open Diag Shape
variable {F G : Enh C D}

private theorem homotopy (p : ((C ⇉ D).hom F G).cycles m) (f : (C.hom X Y).cycles n) :
    Homotopic
      (D.comp ((vert D (K := C.bar) Y).map p.1) (F.first f.1))
      (sign (m*n) • D.comp (G.first f.1) ((vert D (K := C.bar) X).map p.1)) := by
  have h := eval_d p.2.1 (C.single f.1)
  rw [p.2.2,map_zero,LinearMap.zero_apply,C.d_single,f.2.2,map_zero,neg_zero,map_zero,
    smul_zero,sub_zero,(C.prim_single _).delta,map_add,map_add,cross_join,cross_join,
    cross_join,cross_join] at h
  rw [Gr.signs_apply _ (C.bar.deg_point Y),mul_zero,sign_zero,one_smul,G.point,
    map_zero,LinearMap.zero_apply,zero_add,F.point,map_zero,add_zero,
    Gr.signs_apply _ (C.bar.deg_point Y),mul_zero,sign_zero,one_smul,
    Gr.signs_apply _ (C.deg_single f.2.1),map_smul,map_smul,LinearMap.smul_apply] at h
  rw [eq_comm,sub_eq_zero,← eq_sub_iff_add_eq] at h
  refine ⟨sign m • eval p.1 (C.single f.1), ?_⟩
  change (D.hom (F.ob X) (G.ob Y)).d (sign m • eval p.1 (C.single f.1)) = _
  rw [map_smul,h,smul_sub,smul_smul,sign_sq,one_smul,smul_smul,
    sub_eq_add_neg n,mul_add,mul_neg,mul_one,add_comm (m*n),sign_add,sign_neg,
    ← mul_assoc,sign_sq,one_mul]
  rfl

theorem ext_nat (p : (C ⇉ D).Ext F G m) (f : C.Ext X Y n) (e : m+n=k) :
    (F.extMap f).comp (p.atE Y) e =
      sign (m*n) • (p.atE X).comp (G.extMap f) (show n+m=k by omega) := by
  obtain ⟨p,rfl⟩ := Ext.mk_surj p
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  rw [extMap_mk,extMap_mk,Ext.atE,Ext.atE,Strict.extMap_mk,Strict.extMap_mk,
    Ext.comp_mk,Ext.comp_mk,← Ext.mk_smul]
  exact Ext.mk_homotopic (homotopy p f)

theorem nat_ext (p : F ⟶ G) (f : C.Ext X Y n) :
    (F.extMap f).post (atV p Y) = (G.extMap f).pre (atV p X) := by
  have h := ext_nat ((C ⇉ D).asExt p) f (zero_add n)
  rw [zero_mul,sign_zero,one_smul,Ext.atE_as,Ext.atE_as] at h
  exact h

end DGCat.Obj

theorem Strict.enh_extMap {C : DGCat.{0}} {D : DGCat} (F : Strict C D) {X Y m}
    (f : C.Ext X Y m) : F.enh.extMap f = F.extMap f := by
  obtain ⟨f,rfl⟩ := DGCat.Ext.mk_surj f
  rw [DGCat.Obj.extMap_mk,Strict.extMap_mk]
  exact DGCat.Ext.mk_eq (F.enh_first _)

end OAI.NumberTheory.Langlands.DG
