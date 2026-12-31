module

public import OAI.NumberTheory.Langlands.DG.Vec.Read
public import OAI.NumberTheory.Langlands.DG.DGCat.Shift.ExtShift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open CategoryTheory Limits

variable {X Y Z : vec.Obj}

open DGCat

def applyCup (X Y : vec.Obj) : Ch.Cup (vec.hom X Y) X Y where
  act := act
  deg hf hx := act_deg.mp hf hx
  d hf x := by rw [act_d hf, sub_add_cancel]

variable {m n k : ℤ}

def appH (f : vec.Ext X Y m) (e : m+n=k) : X.H n →ₗ[ℚ] Y.H k :=
  (applyCup X Y).mul e f

theorem appH_mk (f : (vec.hom X Y).cycles m) (e : m+n=k) (x : X.cycles n) :
    appH (Ext.mk f) e (X.π n x) = Y.π k ((applyCup X Y).onZ e f x) := rfl

theorem appH_smul (f : vec.Ext X Y m) (e : m+n=k) (q : ℚ) (x) :
    appH (q • f) e x = q • appH f e x :=
  map_smul (((applyCup X Y).mul e).flip x) q f

theorem appH_hom (f : vec.Ext X Y 0) (x : X.H n) :
    appH f (zero_add n) x = H n f.hom x := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  obtain ⟨x,rfl⟩ := hsur _ _ x
  rfl

theorem appH_as (f : X ⟶ Y) (x : X.H n) :
    appH (vec.asExt f) (zero_add n) x = H n f x :=
  appH_hom (vec.asExt f) x

theorem appH_id (x : X.H n) :
    appH (vec.asExt (𝟙 X)) (zero_add n) x = x := by rw [appH_as,H_id]; rfl

theorem appH_comp {p l r : ℤ} (f : vec.Ext X Y m) (g : vec.Ext Y Z p) (e : m+n=r)
    (a : p+m=l) (b : l+n=k) (x : X.H n) :
    appH (f.comp g a) b x = appH g (show p+r=k by omega) (appH f e x) := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  obtain ⟨g,rfl⟩ := Ext.mk_surj g
  obtain ⟨x,rfl⟩ := hsur _ _ x
  rfl

theorem appH_pre (g : vec.Ext Y Z m) (f : X ⟶ Y) (e : m+n=k) (x : X.H n) :
    appH (g.pre f) e x = appH g e (H n f x) := by
  rw [Ext.pre,appH_comp _ _ (zero_add n),appH_as]

theorem appH_post (f : vec.Ext X Y m) (g : Y ⟶ Z) (e : m+n=k) (x : X.H n) :
    appH (f.post g) e x = H k g (appH f e x) := by
  rw [Ext.post,appH_comp _ _ e,appH_as]

def shiftH (s : vec.Shift X m) (e : m+n=k) : s.obj.H n ≃ₗ[ℚ] X.H k where
  __ := appH s.dn e
  toFun := appH s.dn e
  invFun := appH s.up (by omega)
  left_inv x := by
    rw [← appH_comp _ _ e (neg_add_cancel m) (zero_add _), s.dn_up, appH_id]
  right_inv x := by
    rw [← appH_comp _ _ (show -m+k=n by omega) (add_neg_cancel m) (zero_add _),
      s.up_dn, appH_id]

theorem shiftH_target (s : vec.Shift Y m) (f : vec.Ext X Y m) (e : m+n=k) (x : X.H n) :
    shiftH s e (H n (s.target X f) x) = appH f e x := by
  apply (shiftH s e).symm.injective
  rw [LinearEquiv.symm_apply_apply, s.target_eq, ← appH_hom, appH_comp _ _ e]
  rfl

end Vec
end OAI.NumberTheory.Langlands.DG
