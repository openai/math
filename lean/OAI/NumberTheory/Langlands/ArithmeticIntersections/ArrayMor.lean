module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.UnitPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedPP

/-!
# Entrywise extension of arrows on bundles and their reductions

Additional wrappers for bundle arrays. Entrywise arrows on underlying objects,
generic fibers, and reductions. Window PP.

Cf. `Mat.lift`; here use a variant definitional on unit arity (`Mat.one`).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open scoped Ac

namespace Packet.Mat

variable {C : Ac} (F G : AF Mat C)

def liftStrict (f : Mor (F one) (G one)) (a : Mat) : Mor (F a) (G a) :=
  match a with
  | .u => f
  | a => lift F G f a

theorem liftStrict_eq_lift (f : Mor (F one) (G one)) (a : Mat) :
    liftStrict F G f a = lift F G f a := by
  cases a
  case u => exact (lift_one ..).symm
  all_goals rfl

theorem map_liftStrict {D : Ac} (H : AF C D) (f : Mor (F one) (G one)) (a : Mat) :
    H.map (liftStrict F G f a) = liftStrict (F.seq H) (G.seq H) (H.map f) a := by
  rw [liftStrict_eq_lift, liftStrict_eq_lift]
  simp [lift]

end Packet.Mat

namespace Arith
open Packet

variable {R : Arith}

namespace Bundle

variable (A B C : R.Bundle) {a b : Mat}

def objArrays : AF Mat R.C := A.arrays.seq R.obj

def objArrayMat (r : Mor a b) :
    Mor (A.array a).obj (A.array b).obj :=
  (objArrays A).map r

def objArrayHom (f : Mor A.obj B.obj) (a : Mat) :
    Mor (A.array a).obj (B.array a).obj :=
  Mat.liftStrict (objArrays A) (objArrays B) f a

theorem objArrayHom_one (f : Mor A.obj B.obj) :
    objArrayHom A B f Mat.one = f := rfl

@[simp] theorem objArrayHom_aid (a : Mat) :
    objArrayHom A A (aid _) a = aid _ := by
  unfold objArrayHom
  erw [Mat.liftStrict_eq_lift]
  exact Mat.lift_aid ..

set_option backward.isDefEq.respectTransparency.types false in
theorem objArrayHom_seq (f : Mor A.obj B.obj)
    (g : Mor B.obj C.obj) (a : Mat) :
    objArrayHom A C (f ≫ₐ g) a =
    objArrayHom A B f a ≫ₐ objArrayHom B C g a := by
  simp only [objArrayHom, Mat.liftStrict_eq_lift]
  exact (Mat.lift_seq (objArrays A) (objArrays B) f (objArrays C) g a).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem objArrayHom_nat (f : Mor A.obj B.obj)
    (r : Mor a b) :
    objArrayMat A r ≫ₐ objArrayHom A B f b =
    objArrayHom A B f a ≫ₐ objArrayMat B r := by
  simp only [objArrayHom, Mat.liftStrict_eq_lift]
  exact Mat.lift_nat ..

end Bundle

namespace Bundle

variable (A B C : R.Bundle) {a b : Mat}

def genArrays : AF Mat R.G := A.arrays.seq R.gen

def genArrayMat (r : Mor a b) :
    Mor (A.array a).gen (A.array b).gen :=
  (genArrays A).map r

def genArrayHom (f : Mor A.gen B.gen) (a : Mat) :
    Mor (A.array a).gen (B.array a).gen :=
  Mat.liftStrict (genArrays A) (genArrays B) f a

theorem genArrayHom_one (f : Mor A.gen B.gen) :
    genArrayHom A B f Mat.one = f := rfl

@[simp] theorem genArrayHom_aid (a : Mat) :
    genArrayHom A A (aid _) a = aid _ := by
  unfold genArrayHom
  erw [Mat.liftStrict_eq_lift]
  exact Mat.lift_aid ..

set_option backward.isDefEq.respectTransparency.types false in
theorem genArrayHom_seq (f : Mor A.gen B.gen)
    (g : Mor B.gen C.gen) (a : Mat) :
    genArrayHom A C (f ≫ₐ g) a =
    genArrayHom A B f a ≫ₐ genArrayHom B C g a := by
  simp only [genArrayHom, Mat.liftStrict_eq_lift]
  exact (Mat.lift_seq (genArrays A) (genArrays B) f (genArrays C) g a).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem genArrayHom_nat (f : Mor A.gen B.gen)
    (r : Mor a b) :
    genArrayMat A r ≫ₐ genArrayHom A B f b =
    genArrayHom A B f a ≫ₐ genArrayMat B r := by
  simp only [genArrayHom, Mat.liftStrict_eq_lift]
  exact Mat.lift_nat ..

end Bundle

namespace Place

variable (v : Place R) (s t : ℝ) (A B C : R.Bundle) {a b : Mat}

def redArrays : AF Mat R.C := A.arrays.seq (v.red s t)

def redArrayMat (r : Mor a b) :
    Mor (v.reduce s t (A.array a).obj) (v.reduce s t (A.array b).obj) :=
  (redArrays v s t A).map r

def arrayHom (f : Mor (v.reduce s t A.obj) (v.reduce s t B.obj)) (a : Mat) :
    Mor (v.reduce s t (A.array a).obj) (v.reduce s t (B.array a).obj) :=
  Mat.liftStrict (redArrays v s t A) (redArrays v s t B) f a

theorem arrayHom_one (f : Mor (v.reduce s t A.obj) (v.reduce s t B.obj)) :
    arrayHom v s t A B f Mat.one = f := rfl

@[simp] theorem arrayHom_aid (a : Mat) :
    arrayHom v s t A A (aid _) a = aid _ := by
  unfold arrayHom
  erw [Mat.liftStrict_eq_lift]
  exact Mat.lift_aid ..

set_option backward.isDefEq.respectTransparency.types false in
theorem arrayHom_seq (f : Mor (v.reduce s t A.obj) (v.reduce s t B.obj))
    (g : Mor (v.reduce s t B.obj) (v.reduce s t C.obj)) (a : Mat) :
    arrayHom v s t A C (f ≫ₐ g) a =
    arrayHom v s t A B f a ≫ₐ arrayHom v s t B C g a := by
  simp only [arrayHom, Mat.liftStrict_eq_lift]
  exact (Mat.lift_seq (redArrays v s t A) (redArrays v s t B) f (redArrays v s t C) g a).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem arrayHom_nat (f : Mor (v.reduce s t A.obj) (v.reduce s t B.obj))
    (r : Mor a b) :
    redArrayMat v s t A r ≫ₐ arrayHom v s t A B f b =
    arrayHom v s t A B f a ≫ₐ redArrayMat v s t B r := by
  simp only [arrayHom, Mat.liftStrict_eq_lift]
  exact Mat.lift_nat ..

end Place

namespace Place

variable (v : Place R) (s t : ℝ) (A B : R.Bundle)

def arrayPP : PP Mat := (v.redPP s t).pull A.arrays

def arrayCut (a : Mat) :
    (v.arrayPP s t A).pred a ≃o Sb (v.reduce s t (A.array a).obj) :=
  OrderIso.refl _

theorem map_objArrayHom (f : Mor A.obj B.obj) (a : Mat) :
    (v.reduce s t).map (A.objArrayHom B f a) =
    v.arrayHom s t A B ((v.reduce s t).map f) a :=
  Mat.map_liftStrict A.objArrays B.objArrays (v.reduce s t) f a

end Place

namespace Bundle

theorem map_objArrayHom (A B : R.Bundle) (f : Mor A.obj B.obj) (a : Mat) :
    (A.array a).map (B.array a) (A.objArrayHom B f a) =
    A.genArrayHom B (A.map B f) a := by
  exact Mat.map_liftStrict A.arrays B.arrays R.gen f a

end Bundle

end Arith

end OAI.NumberTheory.Langlands.ArithmeticIntersections
