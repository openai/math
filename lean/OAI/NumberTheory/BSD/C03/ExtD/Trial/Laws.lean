module
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Defs

/-!
# Ambient identities needed in conditioning

Internal interface. Concrete cylinder theory is developed separately.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

section
variable {I : Input} (A : Cat.Ambient I.m)

abbrev along (x : I.S.Obj) {y z} (f : I.m.obj y ⟶ₒ I.m.obj z) :
    A.model.obj (x ⊗ₚ y) ⟶ₒ A.model.obj (x ⊗ₚ z) :=
  A.act.map (I.m.tensMap (I.m.obj x).id f)

abbrev alongIso (x : I.S.Obj) {y z} (f : I.m.obj y ≅ₒ I.m.obj z) :
    A.model.obj (x ⊗ₚ y) ≅ₒ A.model.obj (x ⊗ₚ z) :=
  A.act.mapIso (I.m.tensMapIso (.refl (I.m.obj x)) f)

theorem along_hom (x : I.S.Obj) {y z} (e : I.m.obj y ≅ₒ I.m.obj z) :
    along A x e.hom = (alongIso A x e).hom := rfl

theorem along_map (x : I.S.Obj) {y z : I.S.Obj} (f : y ⟶ₚ z) :
    along A x (I.m.map f) = A.model.map (I.S.id x ⊗ₘₚ f) := by
  rw [along, ← I.m.map_id x, I.m.tensMap_map]; rfl

abbrev reassoc (x y z : I.S.Obj) := A.model.mapIso (I.S.associator x y z)

end

class Laws : Prop where
  rii_nat {I : Input} (A : Cat.Ambient I.m) (x : I.S.Obj) {y z} (f : I.m.obj y ⟶ₒ I.m.obj z) :
    (A.rightIso x z).hom ∘ₒ along A x f =
    (A.model.obj x).id ⊗ₕ A.F.map f ∘ₒ (A.rightIso x y).hom
  rii_assoc {I : Input} (A : Cat.Ambient I.m) (x y z) :
    (A.model.obj x).id ⊗ₕ (A.plainIso y z).hom ∘ₒ
      (A.rightIso x (y ⊗ₚ z)).hom ∘ₒ (reassoc A x y z).hom =
    (Obj.assoc _ _ _).hom ∘ₒ
      (A.rightIso x y).hom ⊗ₕ (A.plain.obj z).id ∘ₒ (A.rightIso (x ⊗ₚ y) z).hom
  rii_old {I : Input} (A : Cat.Ambient I.m) (x : I.S.Obj) {y} (U : (I.m.obj y).Cut) :
    (A.rightIso x y).hom.map (A.left x (A.old U)) =
      (A.model.obj x).tensLeft.cut (A.F.cut U)
  right_right {I : Input} (A : Cat.Ambient I.m) (x y z U) :
    (reassoc A x y z).hom.map (A.right z (A.right y U)) = A.right (y ⊗ₚ z) U
  right_left {I : Input} (A : Cat.Ambient I.m) (x y z U) :
    (reassoc A x y z).hom.map (A.right z (A.left x U)) = A.left x (A.right z U)
  left_left {I : Input} (A : Cat.Ambient I.m) (x y z U) :
    (reassoc A x y z).hom.map (A.left (x ⊗ₚ y) U) = A.left x (A.left y U)
  left_old {I : Input} (A : Cat.Ambient I.m) (x : I.S.Obj) {y} (U : (I.m.obj y).Cut) :
    A.left x (A.old U) =
      A.old ((I.m.tensIso x y).hom.comap ((I.m.obj x).tensLeft.cut U))
  right_le {I : Input} (A : Cat.Ambient I.m) {x y z} (U : (A.model.obj x).Cut) (f : I.m.obj y ⟶ₒ I.m.obj z) :
    A.right y U ≤ (along A x f).comap (A.right z U)
  left_comap {I : Input} (A : Cat.Ambient I.m) (x : I.S.Obj) {y z : I.S.Obj}
    (f : y ⟶ₚ z) (U : (A.model.obj z).Cut) :
    A.left x ((A.model.map f).comap U) =
      (A.model.map (I.S.id x ⊗ₘₚ f)).comap (A.left x U)
  len_old {I : Input} (A : Cat.Ambient I.m) (hb : A.b.vol = 1) {x} (U : (I.m.obj x).Cut) :
    len (A.old U) = len U
  len_weave {I : Input} (A : Cat.Ambient I.m) {x y}
    {P Q : (A.model.obj x).Cut} (h : P ≤ Q) (U : (I.m.obj y).Cut) :
    len (A.weave P Q U) = len P * (I.m.obj y).vol + (len Q - len P) * len U
  len_right {I : Input} (A : Cat.Ambient I.m) {x} (y) (U : (A.model.obj x).Cut) :
    len (A.right y U) = len U * (I.m.obj y).vol
  len_left {I : Input} (A : Cat.Ambient I.m) (x) {y} (U : (A.model.obj y).Cut) :
    len (A.left x U) = (I.m.obj x).vol * len U
  right_inf {I : Input} (A : Cat.Ambient I.m) {x} (y) (U V : (A.model.obj x).Cut) :
    A.right y (U ⊓ V) = A.right y U ⊓ A.right y V
  left_inf {I : Input} (A : Cat.Ambient I.m) (x) {y} (U V : (A.model.obj y).Cut) :
    A.left x (U ⊓ V) = A.left x U ⊓ A.left x V
  right_sup {I : Input} (A : Cat.Ambient I.m) {x} (y) (U V : (A.model.obj x).Cut) :
    A.right y (U ⊔ V) = A.right y U ⊔ A.right y V
  right_bot {I : Input} (A : Cat.Ambient I.m) (x y) :
    A.right y (⊥ : (A.model.obj x).Cut) = ⊥
  right_top {I : Input} (A : Cat.Ambient I.m) (x y) :
    A.right y (⊤ : (A.model.obj x).Cut) = ⊤

theorem right_mono [Laws] {I : Input} (A : Cat.Ambient I.m) {x} (y : I.S.Obj) :
    Monotone (A.right y (x := x)) := by
  intro U V h
  rw [← inf_eq_left, ← Laws.right_inf, inf_eq_left.mpr h]

end OAI.NumberTheory.BSD.C03.ExtD.Trial
