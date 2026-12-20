module

public import OAI.NumberTheory.BSD.C06.XP.Base
public import OAI.NumberTheory.BSD.C06.Lex.Pre
public import OAI.NumberTheory.BSD.C06.Lex.Tensor
public import OAI.NumberTheory.BSD.AG.VB.Tensor
import OAI.NumberTheory.BSD.AG.VB.TensorExact

/-!
# Currying binary external products

Fixing one input of the external product yields a module isomorphism.
In particular for pulls along the two projections.

`(H.pull S p).base` and `H.base` are definitionally equal at **default**
transparency. In applying `pullLeft_base` etc., one may need
`change` or explicit annotations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open AG

private theorem inv_square {X : Space} {A B C D : VB X} (e : A ≃ᵥ C) (d : B ≃ᵥ D)
    (f : A ⟶ᵥ B) (g : C ⟶ᵥ D) (h : d.hom.comp f = g.comp e.hom) :
    d.symm.hom.comp g = f.comp e.symm.hom := by
  have q := congrArg (fun k => d.inv.comp (k.comp e.inv)) h.symm
  rw [VB.Hom.assoc, e.hom_inv, VB.Hom.comp_id, VB.Hom.assoc, ← VB.Hom.assoc d.inv d.hom,
    d.inv_hom, VB.Hom.id_comp] at q
  exact q

open ShaFiniteness Stage

variable {S T R : LexChart}

namespace LexMod.XP₂

variable {C : Stage} [C.Tensor] {p : AG.Hom R.X S.X} {q : AG.Hom R.X T.X}
variable {F F' : LexMod S C} {G G' : LexMod T C} {H H' : LexMod R C}
variable (x : XP₂ p q F G H)

section
variable [G.base.tensLeft.Exact] [G'.base.tensLeft.Exact]

/-- XP restricted to the left input. -/
def pullLeft : (H.pull S p).Iso (F.tensRight G.base) where
  app U := x.via U T.baseObj (.ofVB (U.vb.pull p)) (U.vb.pull p).tensorUnit.symm
  naturality U U' f := by
    have h := x.via_naturality
      U T.baseObj (.ofVB (U.vb.pull p)) (U.vb.pull p).tensorUnit.symm
      U' T.baseObj (.ofVB (U'.vb.pull p)) (U'.vb.pull p).tensorUnit.symm
      f T.baseObj.vb.id (f.pull p) (inv_square _ _ _ _ (VB.tensorUnit_natural _))
    rw [G.map_id] at h
    exact h

theorem pullLeft_app (U : S.Obj) :
    x.pullLeft.app U =
      x.via U T.baseObj (.ofVB (U.vb.pull p)) (U.vb.pull p).tensorUnit.symm := rfl

theorem pullLeft_base : x.pullLeft.base = x.base :=
  (x.base_eq_via _ R.baseObj.vb.tensorUnitPerm.iso_isPerm.symm).symm

theorem IsMap.pullLeft {x : XP₂ p q F G H} {y : XP₂ p q F' G' H'}
    {f : F.Hom F'} {g : G.Hom G'} {k : H.Hom H'} (h : x.IsMap y f g k) :
    y.pullLeft.hom.comp (k.pre (.pull S R p)) =
      (f.tensRight g.base).comp x.pullLeft.hom :=
  Hom.ext fun U => h.via U T.baseObj (.ofVB (U.vb.pull p)) (U.vb.pull p).tensorUnit.symm

end

section
variable [F.base.tensLeft.Exact] [F'.base.tensLeft.Exact]

/-- XP restricted to the right input. -/
def pullRight : (H.pull T q).Iso (G.tensLeft F.base) where
  app V := x.via S.baseObj V (.ofVB (V.vb.pull q)) (V.vb.pull q).unitTensor.symm
  naturality V V' g := by
    have h := x.via_naturality
      S.baseObj V (.ofVB (V.vb.pull q)) (V.vb.pull q).unitTensor.symm
      S.baseObj V' (.ofVB (V'.vb.pull q)) (V'.vb.pull q).unitTensor.symm
      S.baseObj.vb.id g (g.pull q) (inv_square _ _ _ _ (VB.unitTensor_natural _))
    rw [F.map_id] at h
    exact h

theorem pullRight_app (V : T.Obj) :
    x.pullRight.app V =
      x.via S.baseObj V (.ofVB (V.vb.pull q)) (V.vb.pull q).unitTensor.symm := rfl

theorem pullRight_base : x.pullRight.base = x.base :=
  (x.base_eq_via _ R.baseObj.vb.unitTensorPerm.iso_isPerm.symm).symm

theorem IsMap.pullRight {x : XP₂ p q F G H} {y : XP₂ p q F' G' H'}
    {f : F.Hom F'} {g : G.Hom G'} {k : H.Hom H'} (h : x.IsMap y f g k) :
    y.pullRight.hom.comp (k.pre (.pull T R q)) =
      (g.tensLeft f.base).comp x.pullRight.hom :=
  Hom.ext fun V => h.via S.baseObj V (.ofVB (V.vb.pull q)) (V.vb.pull q).unitTensor.symm

end

end LexMod.XP₂

namespace LexChart.Pre

variable (S T R)

@[implicit_reducible] def tensorLeft (E : VB R.X) : Pre R R where
  obj U := .ofVB (E.tensor U.vb)
  map _ _ f := E.id.tensor f
  map_id _ := VB.Hom.id_tensor_id ..
  map_comp _ _ _ _ _ := by rw [← VB.Hom.comp_tensor_comp, VB.Hom.id_comp]
  map_add _ _ _ _ := VB.Hom.tensor_add ..
  map_ses _ _ _ _ _ h := by exact h.id_tensor E

@[implicit_reducible] def tensorRight (E : VB R.X) : Pre R R where
  obj U := .ofVB (U.vb.tensor E)
  map _ _ f := f.tensor E.id
  map_id _ := VB.Hom.id_tensor_id ..
  map_comp _ _ _ _ _ := by rw [← VB.Hom.comp_tensor_comp, VB.Hom.id_comp]
  map_add _ _ _ _ := VB.Hom.add_tensor ..
  map_ses _ _ _ _ _ h := by exact h.tensor_id E

variable (p : AG.Hom R.X S.X) (q : AG.Hom R.X T.X)

@[implicit_reducible] def fixLeft (U : S.Obj) : Pre T R :=
  (tensorLeft R (U.vb.pull p)).comp (.pull T R q)

@[implicit_reducible] def fixRight (V : T.Obj) : Pre S R :=
  (tensorRight R (V.vb.pull q)).comp (.pull S R p)

variable {S T R} {k : Type} [CommRing k] [Over k R.X]

theorem isLinear_tensorLeft (E : VB R.X) : (tensorLeft R E).IsLinear k :=
  ⟨fun _ _ _ _ => VB.Hom.tensor_smul ..⟩

theorem isLinear_tensorRight (E : VB R.X) : (tensorRight R E).IsLinear k :=
  ⟨fun _ _ _ _ => VB.Hom.smul_tensor ..⟩

end LexChart.Pre

namespace LexMod.XP₂

variable {C : Stage} [C.Tensor] {p : AG.Hom R.X S.X} {q : AG.Hom R.X T.X}
variable {F F' : LexMod S C} {G G' : LexMod T C} {H H' : LexMod R C}
variable (x : XP₂ p q F G H)

section
variable (U : S.Obj) [(F.obj U).tensLeft.Exact] [(F'.obj U).tensLeft.Exact]

def fixLeft : (H.pre (.fixLeft S T R p q U)).Iso (G.tensLeft (F.obj U)) where
  app V := x.iso U V
  naturality V V' g := by
    have h := x.naturality U U V V' U.vb.id g
    rw [F.map_id] at h
    exact h

@[simp] theorem fixLeft_app (V : T.Obj) : (x.fixLeft U).app V = x.iso U V := rfl

theorem IsMap.fixLeft {x : XP₂ p q F G H} {y : XP₂ p q F' G' H'}
    {f : F.Hom F'} {g : G.Hom G'} {k : H.Hom H'} (h : x.IsMap y f g k) :
    (y.fixLeft U).hom.comp (k.pre (.fixLeft S T R p q U)) =
      (g.tensLeft (f.app U)).comp (x.fixLeft U).hom :=
  Hom.ext (h U)

end

section
variable (V : T.Obj) [(G.obj V).tensLeft.Exact] [(G'.obj V).tensLeft.Exact]

def fixRight : (H.pre (.fixRight S T R p q V)).Iso (F.tensRight (G.obj V)) where
  app U := x.iso U V
  naturality U U' f := by
    have h := x.naturality U U' V V f V.vb.id
    rw [G.map_id] at h
    exact h

@[simp] theorem fixRight_app (U : S.Obj) : (x.fixRight V).app U = x.iso U V := rfl

theorem IsMap.fixRight {x : XP₂ p q F G H} {y : XP₂ p q F' G' H'}
    {f : F.Hom F'} {g : G.Hom G'} {k : H.Hom H'} (h : x.IsMap y f g k) :
    (y.fixRight V).hom.comp (k.pre (.fixRight S T R p q V)) =
      (f.tensRight (g.app V)).comp (x.fixRight V).hom :=
  Hom.ext fun U => h U V

end

end LexMod.XP₂
end OAI.NumberTheory.BSD
