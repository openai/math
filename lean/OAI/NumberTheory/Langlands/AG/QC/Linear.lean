module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linearity of QC
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}

section

local instance : Zero (M ⟶ N) where
  zero := Hom.mk' (fun _ => 0) (by simp)

local instance : Add (M ⟶ N) where
  add f g := Hom.mk' (fun x => f.appL x + g.appL x) (by simp)

local instance : Neg (M ⟶ N) where
  neg f := Hom.mk' (fun x => -f.appL x) (by simp)

local instance : AddCommGroup (M ⟶ N) where
  sub f g := Hom.mk' (fun x => f.appL x - g.appL x) (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := hom_ext fun _ x v => add_assoc (f.app x v) (g.app x v) (h.app x v)
  zero_add f := hom_ext fun _ x v => zero_add (f.app x v)
  add_zero f := hom_ext fun _ x v => add_zero (f.app x v)
  neg_add_cancel f := hom_ext fun _ x v => neg_add_cancel (f.app x v)
  add_comm f g := hom_ext fun _ x v => add_comm (f.app x v) (g.app x v)
  sub_eq_add_neg f g := hom_ext fun _ x v => sub_eq_add_neg (f.app x v) (g.app x v)

instance : Preadditive (QC X) where
  add_comp _ _ _ f f' g := hom_ext fun _ x v => g.app_add x (f.app x v) (f'.app x v)
  comp_add _ _ _ _ _ _ := rfl


end

@[simp] lemma zero_app (x : X A) (v : M.obj x) : (0 : M ⟶ N).app x v = 0 := rfl

@[simp] lemma add_app (f g : M ⟶ N) (x : X A) (v : M.obj x) :
    (f + g).app x v = f.app x v + g.app x v := rfl

@[simp] lemma neg_app (f : M ⟶ N) (x : X A) (v : M.obj x) :
    (-f).app x v = -f.app x v := rfl

@[simp] lemma sub_app (f g : M ⟶ N) (x : X A) (v : M.obj x) :
    (f - g).app x v = f.app x v - g.app x v := rfl

instance (x : X A) : (ev x).Additive where
  map_add := by intros; rfl

instance (f : X ⟶ Y) : (pull f).Additive where
  map_add := by intros; rfl

section

local instance : SMul k (M ⟶ N) where
  smul r f := Hom.mk' (fun {A} x => algebraMap k A r • f.appL x) (by
    intro A B _ _ φ _ _
    simp only [LinearMap.smul_apply, Hom.appL_apply, Hom.naturality, map_smul']
    rw [show φ _ = _ from φ.hom.commutes r])


private lemma smul_app_aux (r : k) (f : M ⟶ N) (x : X A) (v : M.obj x) :
    (r • f).app x v = algebraMap k A r • f.app x v :=
  rfl

local instance : Module k (M ⟶ N) where
  one_smul _ := by ext; simp [smul_app_aux]
  mul_smul _ _ _ := by ext; simp [smul_app_aux, mul_smul]
  smul_zero _ := by ext; simp [smul_app_aux]
  zero_smul _ := by ext; simp [smul_app_aux]
  add_smul _ _ _ := by ext; simp [smul_app_aux, add_smul]
  smul_add _ _ _ := by ext; simp [smul_app_aux]

instance : Linear k (QC X) where
  smul_comp _ _ _ r f g :=
    hom_ext fun A x v => g.app_smul x (algebraMap k A r) (f.app x v)
  comp_smul _ _ _ _ _ _ := rfl

end

@[simp] lemma smul_app (r : k) (f : M ⟶ N) (x : X A) (v : M.obj x) :
    (r • f).app x v = algebraMap k A r • f.app x v :=
  rfl

instance (f : X ⟶ Y) : (pull f).Linear k where
  map_smul := by intros; rfl

end OAI.NumberTheory.Langlands.AG.QC
