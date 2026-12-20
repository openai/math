module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowMap
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower

/-! # Linear structure on wide subcategories -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} [C.Ab]

/-- Restriction to a wide subcategory. -/
def Center.narrow (P : C.Ob → Prop) [Wide P] (s : C.Center) : (C.narrow P).Center where
  app X := (s.app X.widen).narrow
    (by rw [(s.on _).src]; exact X.widen_property)
    (by rw [(s.on _).tgt]; exact X.widen_property)
  on X := Arr.widen_on.mp (s.on X.widen)
  natural f := Arr.widen_injective (s.natural f.widen)
  stable X U h := s.stable X.widen U.widen h

variable {P : C.Ob → Prop} [Wide P]

@[simp] lemma Center.widen_narrow_app (s : C.Center) (X : (C.narrow P).Ob) :
    ((s.narrow P).app X).widen = s.app X.widen := rfl

variable {K L : Type*} [Field K] [Field L] [C.Linear K]

instance : (C.narrow P).Linear K where
  scalar a := (Linear.scalar a).narrow P
  add X a b := Arr.widen_injective (Linear.add X.widen a b)
  mul X a b := Arr.widen_injective (Linear.mul X.widen a b)
  one X := Arr.widen_injective (Linear.one (K := K) X.widen)

@[simp] lemma Ob.widen_sca (X : (C.narrow P).Ob) (a : K) :
    (X.sca a).widen = X.widen.sca a := rfl
@[simp] lemma Arr.widen_smul (a : K) (f : (C.narrow P).Arr) :
    (a • f).widen = a • f.widen := rfl

instance : (C.narrowIncl P).Linear K where
  sca _ _ _ := rfl

instance [C.Tensor] [WideTensor P] [C.Compatible K] : (C.narrow P).Compatible K where
  tensor X Y a := Arr.widen_injective (Compatible.tensor X.widen Y.widen a)

instance [Algebra K L] [C.Linear L] [C.Tower K L] : (C.narrow P).Tower K L where
  sca X a := Arr.widen_injective (Tower.sca (L := L) X.widen a)

end OAI.NumberTheory.BSD.RADCOM.Sheet
