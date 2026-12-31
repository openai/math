module

public import OAI.NumberTheory.Langlands.DG.Ext

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat.Shift

open CategoryTheory

variable {C : DGCat} {X Y Z : C.Obj} {m : ℤ}

def up (s : C.Shift X m) : C.Ext X s.obj (-m) := Ext.mk ⟨_,s.to_deg,s.d_to⟩
def dn (s : C.Shift X m) : C.Ext s.obj X m := Ext.mk ⟨_,s.from_deg,s.d_from⟩

theorem up_dn (s : C.Shift X m) :
    s.up.comp s.dn (add_neg_cancel _) = C.asExt (𝟙 _) := by
  rw [up,dn,Ext.comp_mk]
  exact Ext.mk_eq (g := C.zid _) s.left_inv

theorem dn_up (s : C.Shift X m) :
    s.dn.comp s.up (neg_add_cancel _) = C.asExt (𝟙 _) := by
  rw [up,dn,Ext.comp_mk]
  exact Ext.mk_eq (g := C.zid _) s.right_inv

theorem target_eq (s : C.Shift Y m) (f : C.Ext X Y m) :
    s.target X f = (f.comp s.up (neg_add_cancel _)).hom := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  rfl

theorem source_eq (s : C.Shift X (-m)) (f : C.Ext X Y m) :
    s.source Y f = (s.dn.comp f (add_neg_cancel _)).hom := by
  obtain ⟨f,rfl⟩ := Ext.mk_surj f
  rfl

theorem target_pre (s : C.Shift Z m) (g : C.Ext Y Z m) (f : X ⟶ Y) :
    s.target X (g.pre f) = f ≫ s.target Y g := by
  rw [target_eq, target_eq, Ext.pre, Ext.assoc _ _ _ (neg_add_cancel _), Ext.hom_comp]
  rfl

theorem source_post (s : C.Shift X (-m)) (f : C.Ext X Y m) (g : Y ⟶ Z) :
    s.source Z (f.post g) = s.source Y f ≫ g := by
  rw [source_eq, source_eq, Ext.post,
    ← Ext.assoc _ _ _ (zero_add _) (add_neg_cancel _) (zero_add 0), Ext.hom_comp]
  rfl

end DGCat.Shift
end OAI.NumberTheory.Langlands.DG
