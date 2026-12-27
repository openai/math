module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Dual
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Rational linear maps from DG operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

section General

variable (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R]
  (i : ℤ)

def sliceIn : A.slice i →ₗ[R] A := (A.sliceSubmodule R i).subtype

@[simp] theorem sliceIn_apply (x) : A.sliceIn R i x = x := rfl

theorem sliceIn_injective : Function.Injective (A.sliceIn R i) :=
  Subtype.val_injective

theorem range_sliceIn : (A.sliceIn R i).range = A.sliceSubmodule R i :=
  Submodule.range_subtype _

theorem sliceIn_comp_proj :
    A.sliceIn R i ∘ₗ A.sliceProjLinear R i = A.partLinear R i := rfl

theorem proj_comp_sliceIn :
    A.sliceProjLinear R i ∘ₗ A.sliceIn R i = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (mem_slice.mp x.2).eq

theorem sliceProjLinear_surjective : Function.Surjective (A.sliceProjLinear R i) :=
  fun x => ⟨x, Subtype.ext (mem_slice.mp x.2).eq⟩

theorem range_partLinear : (A.partLinear R i).range = A.sliceSubmodule R i := by
  rw [← sliceIn_comp_proj, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (A.sliceProjLinear_surjective R i),
    Submodule.map_top, range_sliceIn]

end General

section

variable {A B C : DG} [Module ℚ A] [Module ℚ B] [Module ℚ C] {k : ℤ}

theorem Hom.linear_rat (f : A.Hom B k) : f.Linear ℚ :=
  map_rat_smul f

theorem Pair.bilinear_rat (p : A.Pair B C) : p.Bilinear ℚ where
  smul_left _ _ y := map_rat_smul (p.toAddMonoidHom.flip y) ..
  smul_right _ x _ := map_rat_smul (p x) ..

def Hom.overQ (f : A.Hom B k) : A →ₗ[ℚ] B := f.toAddMonoidHom.toRatLinearMap

@[simp] theorem Hom.overQ_apply (f : A.Hom B k) (x) : f.overQ x = f x := rfl

def Pair.overQ (p : A.Pair B C) : A →ₗ[ℚ] B →ₗ[ℚ] C := p.bilinear_rat.map

@[simp] theorem Pair.overQ_apply (p : A.Pair B C) (x y) : p.overQ x y = p x y := rfl

variable [A.Linear ℚ] [B.Linear ℚ] [C.Linear ℚ]

def Hom.sliceMapQ (f : A.Hom B k) (i j : ℤ) (h : i+k = j) :
    A.slice i →ₗ[ℚ] B.slice j :=
  (f.sliceMap i j h).toRatLinearMap

@[simp] theorem Hom.coe_sliceMapQ (f : A.Hom B k) (i j h x) :
    (f.sliceMapQ i j h x : B) = f x := rfl

def Hom.sliceQ (f : A.Hom B) (i : ℤ) :
    A.slice i →ₗ[ℚ] B.slice i :=
  f.sliceMapQ i i (add_zero _)

@[simp] theorem Hom.coe_sliceQ (f : A.Hom B) (i x) :
    (f.sliceQ i x : B) = f x := rfl

end

section

variable {A B C : DG} {R : Type} [CommRing R] [Module R A] [Module R B] [Module R C]
  [A.Linear R] [B.Linear R] [C.Linear R]
  {p : A.Pair B C}

def Pair.Bilinear.sliceProd (hp : p.Bilinear R)
    (i j k : ℤ) (h : i+j = k) :
    A.slice i →ₗ[R] B.slice j →ₗ[R] C.slice k where
  toFun x :=
    ((hp.map x).comp (B.sliceIn R j)).codRestrict (C.sliceSubmodule R k)
      (fun y => (p.deg (mem_slice.mp x.2) (mem_slice.mp y.2)).cast h)
  map_add' x x' := LinearMap.ext (fun y => Subtype.ext (by
    change p ((x : A) + x') y = p x y + p x' y
    simp))
  map_smul' a x := LinearMap.ext (fun y => Subtype.ext (hp.smul_left a x y))

@[simp] theorem Pair.Bilinear.coe_sliceProd (hp : p.Bilinear R)
    (i j k h x y) :
    (hp.sliceProd i j k h x y : C) = p x y := rfl

end

section

variable {A B C : DG} [Module ℚ A] [Module ℚ B] [Module ℚ C]
  [A.Linear ℚ] [B.Linear ℚ] [C.Linear ℚ]

def Pair.sliceProdQ (p : A.Pair B C) (i j k : ℤ) (h : i+j = k) :
    A.slice i →ₗ[ℚ] B.slice j →ₗ[ℚ] C.slice k :=
  p.bilinear_rat.sliceProd i j k h

@[simp] theorem Pair.coe_sliceProdQ (p : A.Pair B C) (i j k h x y) :
    (p.sliceProdQ i j k h x y : C) = p x y := rfl

end

end DG

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
