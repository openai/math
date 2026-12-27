module
public import Mathlib.Algebra.Ring.TransferInstance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray.BoundedArray

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace BoundedArray

/-- Fast wrapper type for bounded arrays. -/
@[ext]
structure R (I : Type*) where
  val : I → AlgebraicClosure ℚ
  property : IsBounded val

namespace R

variable {I : Type*}

def equivType : R I ≃ B I where
  toFun x := ⟨x.val,x.property⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : CommRing (R I) := equivType.commRing

@[simp] theorem val_add (x y : R I) : (x+y).val = x.val+y.val := rfl
@[simp] theorem val_mul (x y : R I) : (x*y).val = x.val*y.val := rfl
@[simp] theorem val_zero : (0 : R I).val = 0 := rfl
@[simp] theorem val_one : (1 : R I).val = 1 := rfl
@[simp] theorem val_neg (x : R I) : (-x).val = -x.val := rfl

def const (I : Type*) : AlgebraicClosure ℚ →+* R I where
  toFun x := ⟨fun _ => x, IsBounded.const _⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

instance : Algebra (AlgebraicClosure ℚ) (R I) :=
  (const I).toAlgebra

instance : Algebra ℚ (R I) :=
  ((const I).comp (algebraMap ℚ _)).toAlgebra

@[simp] theorem val_algebraMap (x) (i : I) :
    (algebraMap (AlgebraicClosure ℚ) (R I) x).val i = x := rfl

@[simp] theorem val_rat (x) (i : I) :
    (algebraMap ℚ (R I) x).val i = algebraMap ℚ _ x := rfl

def eval (i : I) : R I →ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

def evalRat (i : I) : R I →ₐ[ℚ] AlgebraicClosure ℚ where
  toRingHom := (eval i).toRingHom
  commutes' _ := rfl

@[simp] theorem eval_apply (i : I) (x) : eval i x = x.val i := rfl
@[simp] theorem evalRat_apply (i : I) (x) : evalRat i x = x.val i := rfl

def equiv : R I ≃ₐ[AlgebraicClosure ℚ] B I where
  toEquiv := equivType
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem val_equiv (x : R I) : (equiv x).val = x.val := rfl
@[simp] theorem val_equiv_symm (x : B I) : (equiv.symm x).val = x.val := rfl

end R
end BoundedArray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
