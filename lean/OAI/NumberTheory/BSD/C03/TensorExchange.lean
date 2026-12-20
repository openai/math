module

public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.Cat.PairExtra

/-!
# Three- and four-slot exchanges for bundles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Bundle
open ShaFiniteness Stage
variable {A : AC} [A.Tensor]
  {X Y Z T X' Y' Z' T' : A.Bundle}
  (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') (h : Z ⟶ᵦ Z') (k : T ⟶ᵦ T')

section
variable (X Y Z)

def exchangeLeft :
    X ⊗ᵦ Y ⊗ᵦ Z ≅ᵦ Y ⊗ᵦ X ⊗ᵦ Z where
  obj := Obj.exchangeLeft X.obj Y.obj Z.obj
  fiber := Obj.exchangeLeft X.fiber Y.fiber Z.fiber
  comm := AddFun.Link.rel_exchangeLeft X.link Y.link Z.link

@[simp] theorem exchangeLeft_obj :
    (exchangeLeft X Y Z).obj = Obj.exchangeLeft X.obj Y.obj Z.obj := rfl

@[simp] theorem exchangeLeft_fiber :
    (exchangeLeft X Y Z).fiber = Obj.exchangeLeft X.fiber Y.fiber Z.fiber := rfl

@[simp] theorem exchangeLeft_symm :
    (exchangeLeft X Y Z).symm = exchangeLeft Y X Z :=
  Iso.ext (Obj.exchangeLeft_symm X.obj Y.obj Z.obj)

end

theorem exchangeLeft_nat :
    (exchangeLeft X' Y' Z').hom ∘ᵦ f ⊗ₕᵦ g ⊗ₕᵦ h =
      g ⊗ₕᵦ f ⊗ₕᵦ h ∘ᵦ (exchangeLeft X Y Z).hom :=
  Hom.ext (Obj.exchangeLeft_nat f.obj g.obj h.obj)

section
variable (X Y Z)

def exchangeRight :
    (X ⊗ᵦ Y) ⊗ᵦ Z ≅ᵦ (X ⊗ᵦ Z) ⊗ᵦ Y where
  obj := Obj.exchangeRight X.obj Y.obj Z.obj
  fiber := Obj.exchangeRight X.fiber Y.fiber Z.fiber
  comm := AddFun.Link.rel_exchangeRight X.link Y.link Z.link

@[simp] theorem exchangeRight_obj :
    (exchangeRight X Y Z).obj = Obj.exchangeRight X.obj Y.obj Z.obj := rfl

@[simp] theorem exchangeRight_fiber :
    (exchangeRight X Y Z).fiber = Obj.exchangeRight X.fiber Y.fiber Z.fiber := rfl

@[simp] theorem exchangeRight_symm :
    (exchangeRight X Y Z).symm = exchangeRight X Z Y :=
  Iso.ext (Obj.exchangeRight_symm X.obj Y.obj Z.obj)

end

theorem exchangeRight_nat :
    (exchangeRight X' Y' Z').hom ∘ᵦ (f ⊗ₕᵦ g) ⊗ₕᵦ h =
      (f ⊗ₕᵦ h) ⊗ₕᵦ g ∘ᵦ (exchangeRight X Y Z).hom :=
  Hom.ext (Obj.exchangeRight_nat f.obj g.obj h.obj)

section
variable (X Y Z T)

def interchange :
    (X ⊗ᵦ Y) ⊗ᵦ Z ⊗ᵦ T ≅ᵦ (X ⊗ᵦ Z) ⊗ᵦ Y ⊗ᵦ T where
  obj := Obj.interchange X.obj Y.obj Z.obj T.obj
  fiber := Obj.interchange X.fiber Y.fiber Z.fiber T.fiber
  comm := AddFun.Link.rel_interchange X.link Y.link Z.link T.link

@[simp] theorem interchange_obj :
    (interchange X Y Z T).obj = Obj.interchange X.obj Y.obj Z.obj T.obj := rfl

@[simp] theorem interchange_fiber :
    (interchange X Y Z T).fiber = Obj.interchange X.fiber Y.fiber Z.fiber T.fiber := rfl

@[simp] theorem interchange_symm :
    (interchange X Y Z T).symm = interchange X Z Y T :=
  Iso.ext (Obj.interchange_symm X.obj Y.obj Z.obj T.obj)

end

theorem interchange_nat :
    (interchange X' Y' Z' T').hom ∘ᵦ (f ⊗ₕᵦ g) ⊗ₕᵦ h ⊗ₕᵦ k =
      (f ⊗ₕᵦ h) ⊗ₕᵦ g ⊗ₕᵦ k ∘ᵦ (interchange X Y Z T).hom :=
  Hom.ext (Obj.interchange_nat f.obj g.obj h.obj k.obj)

end OAI.NumberTheory.BSD.AC.Bundle
