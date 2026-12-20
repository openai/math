module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import Mathlib.Algebra.Algebra.Hom
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Tensor endomorphisms

Tensor operations on bundled Hom and End:

* `f.tensor g`
* `X.endRight Y : X.End →+* (X * Y).End`
* `X.endLeft Y : X.End →+* (Y * X).End`
* `endRightAlg` and `endLeftAlg` in linear case
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open Arr

variable {C : Sheet} [C.Tensor] {X X' X'' Y Y' Y'' : C.Ob}

namespace Hom

def tensor (f : X.Hom X') (g : Y.Hom Y') : (X * Y).Hom (X' * Y') :=
  ⟨f.arr * g.arr, ⟨(Tensor.src_mul ..).trans (by simp),
    (Tensor.tgt_mul ..).trans (by simp)⟩⟩

@[simp] theorem arr_tensor (f : X.Hom X') (g : Y.Hom Y') :
    (f.tensor g).arr = f.arr * g.arr := rfl

variable (f f' : X.Hom X') (g g' : Y.Hom Y')

@[simp] theorem tensor_zero : f.tensor (0 : Y.Hom Y') = 0 := by apply ext; simp
@[simp] theorem zero_tensor : (0 : X.Hom X').tensor g = 0 := by apply ext; simp

theorem tensor_add : f.tensor (g + g') = f.tensor g + f.tensor g' :=
  ext (mul_add_arr _ (g.par g'))

theorem add_tensor : (f + f').tensor g = f.tensor g + f'.tensor g :=
  ext (add_mul_arr (f.par f') _)

@[simp] theorem tensor_neg : f.tensor (-g) = -f.tensor g := ext (mul_neg_arr ..)
@[simp] theorem neg_tensor : (-f).tensor g = -f.tensor g := ext (neg_mul_arr ..)

theorem tensor_sub : f.tensor (g - g') = f.tensor g - f.tensor g' :=
  ext (mul_sub_arr _ (g.par g'))

theorem sub_tensor : (f - f').tensor g = f.tensor g - f'.tensor g :=
  ext (sub_mul_arr (f.par f') _)

section
variable {ι : Type*}

theorem tensor_sum (s : Finset ι) (a : ι → Y.Hom Y') :
    f.tensor (∑ i ∈ s, a i) = ∑ i ∈ s, f.tensor (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, tensor_add, ih, Finset.sum_insert h]

theorem sum_tensor (s : Finset ι) (a : ι → X.Hom X') :
    (∑ i ∈ s, a i).tensor g = ∑ i ∈ s, (a i).tensor g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, add_tensor, ih, Finset.sum_insert h]

end

@[simp] theorem one_tensor_one : (1 : X.End).tensor (1 : Y.End) = 1 :=
  ext (Ob.id_mul X Y).symm

theorem tensor_comp_tensor (h : X'.Hom X'') (i : Y'.Hom Y'') :
    (h.tensor i).comp (f.tensor g) = (h.comp f).tensor (i.comp g) :=
  ext (comp_mul_comp (by simp) (by simp)).symm

theorem tensor_mul_tensor (a a' : X.End) (b b' : Y.End) :
    a.tensor b * a'.tensor b' = (a * a').tensor (b * b') :=
  tensor_comp_tensor ..

theorem tensor_commute {a a' : X.End} {b b' : Y.End} (ha : Commute a a') (hb : Commute b b') :
    Commute (a.tensor b) (a'.tensor b') := by
  show _ * _ = _ * _
  rw [tensor_mul_tensor, tensor_mul_tensor, ha.eq, hb.eq]

theorem tensor_assoc_arr {Z Z' : C.Ob} (h : Z.Hom Z') :
    ((f.tensor g).tensor h).arr = (f.tensor (g.tensor h)).arr :=
  mul_assoc _ _ _

end Hom

/-- Tensor on right with identity. -/
def endRight (X Y : C.Ob) : X.End →+* (X * Y).End where
  toFun a := a.tensor 1
  map_add' a a' := Hom.add_tensor a a' 1
  map_zero' := Hom.zero_tensor 1
  map_mul' a b := by rw [Hom.tensor_mul_tensor, mul_one]
  map_one' := Hom.one_tensor_one

/-- Tensor on left with identity. -/
def endLeft (X Y : C.Ob) : X.End →+* (Y * X).End where
  toFun a := (1 : Y.End).tensor a
  map_add' a a' := Hom.tensor_add 1 a a'
  map_zero' := Hom.tensor_zero 1
  map_mul' a b := by rw [Hom.tensor_mul_tensor, mul_one]
  map_one' := Hom.one_tensor_one

section
variable (X Y)

theorem endRight_apply (a : X.End) : X.endRight Y a = a.tensor 1 := rfl
theorem endLeft_apply (a : X.End) : X.endLeft Y a = (1 : Y.End).tensor a := rfl

@[simp] theorem arr_endRight (a : X.End) : (X.endRight Y a).arr = a.arr * Y.id := rfl
@[simp] theorem arr_endLeft (a : X.End) : (X.endLeft Y a).arr = Y.id * a.arr := rfl

theorem endRight_mul_endLeft (a : X.End) (b : Y.End) :
    X.endRight Y a * Y.endLeft X b = a.tensor b := by
  rw [endRight_apply, endLeft_apply, Hom.tensor_mul_tensor, mul_one, one_mul]

theorem endLeft_mul_endRight (a : X.End) (b : Y.End) :
    Y.endLeft X b * X.endRight Y a = a.tensor b := by
  rw [endRight_apply, endLeft_apply, Hom.tensor_mul_tensor, mul_one, one_mul]

theorem endRight_endLeft_commute (a : X.End) (b : Y.End) :
    Commute (X.endRight Y a) (Y.endLeft X b) :=
  (X.endRight_mul_endLeft Y a b).trans (X.endLeft_mul_endRight Y a b).symm

end

variable {K : Type*} [Field K] [C.Linear K] [C.Compatible K]

namespace Hom

@[simp] theorem algebraMap_tensor_one (a : K) :
    (algebraMap K X.End a).tensor (1 : Y.End) = algebraMap K (X * Y).End a :=
  ext (Compatible.tensor X Y a).symm

@[simp] theorem one_tensor_algebraMap (a : K) :
    (1 : X.End).tensor (algebraMap K Y.End a) = algebraMap K (X * Y).End a := by
  apply ext
  show X.id * Y.sca a = (X * Y).sca a
  apply (mono_swap X Y).cancel (by simp) (by simp)
  rw [swap_nat_on (show X.id :ₒ X ⟶ X from ⟨rfl,rfl⟩) (Y.sca_on a), ← Compatible.tensor,
      comp_sca a (src_swap X Y), sca_comp a (tgt_swap X Y)]

theorem algebraMap_tensor_algebraMap (a b : K) :
    (algebraMap K X.End a).tensor (algebraMap K Y.End b) =
      algebraMap K (X * Y).End (a * b) := by
  rw [← endRight_mul_endLeft, endRight_apply, endLeft_apply, algebraMap_tensor_one,
      one_tensor_algebraMap, map_mul]

variable (f : X.Hom X') (g : Y.Hom Y')

omit [C.Tensor] [C.Compatible K] in
private theorem a_comp (a : K) : (algebraMap K X'.End a).comp f = a • f :=
  ext (sca_comp a f.on.tgt)

theorem smul_tensor (a : K) : (a • f).tensor g = a • (f.tensor g) := by
  rw [← a_comp _ a, ← a_comp _ a]
  conv => lhs; arg 2; rw [← one_comp g]
  rw [← tensor_comp_tensor, algebraMap_tensor_one]

theorem tensor_smul (a : K) : f.tensor (a • g) = a • (f.tensor g) := by
  rw [← a_comp _ a, ← a_comp _ a]
  conv => lhs; arg 1; rw [← one_comp f]
  rw [← tensor_comp_tensor, one_tensor_algebraMap]

end Hom

def endRightAlg (X Y : C.Ob) (K : Type*) [Field K] [C.Linear K] [C.Compatible K] :
    X.End →ₐ[K] (X * Y).End where
  __ := X.endRight Y
  commutes' a := Hom.algebraMap_tensor_one a

def endLeftAlg (X Y : C.Ob) (K : Type*) [Field K] [C.Linear K] [C.Compatible K] :
    X.End →ₐ[K] (Y * X).End where
  __ := X.endLeft Y
  commutes' a := Hom.one_tensor_algebraMap a

theorem endRightAlg_apply (X Y : C.Ob) (a : X.End) :
    X.endRightAlg Y K a = X.endRight Y a := rfl
theorem endLeftAlg_apply (X Y : C.Ob) (a : X.End) :
    X.endLeftAlg Y K a = X.endLeft Y a := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
