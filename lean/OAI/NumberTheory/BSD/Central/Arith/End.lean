module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.C03.MapsMore

/-! # Endomorphism rings of bundles -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} (B : A.Bundle)

abbrev End := B ⟶ᵦ B

instance : One B.End := ⟨B.id⟩

instance : Mul B.End := ⟨Hom.comp⟩

instance : Ring B.End where
  mul_assoc := Hom.comp_assoc
  one_mul := Hom.id_comp
  mul_one := Hom.comp_id
  left_distrib := Hom.comp_add
  right_distrib := Hom.add_comp
  mul_zero := Hom.comp_zero
  zero_mul := Hom.zero_comp

def objEnd : B.End →+* B.obj.End where
  toFun := Hom.obj
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def fiberEnd : B.End →+* B.fiber.End where
  toFun := Hom.fiber
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem objEnd_apply (f : B.End) : B.objEnd f = f.obj := rfl

@[simp] theorem fiberEnd_apply (f : B.End) : B.fiberEnd f = f.fiber := rfl

variable {B}

namespace Hom

theorem one_def : (1 : B.End) = B.id := rfl

theorem mul_def (f g : B.End) : f * g = f ∘ᵦ g := rfl

@[simp] theorem one_obj : (1 : B.End).obj = 1 := rfl

@[simp] theorem mul_obj (f g : B.End) : (f * g).obj = f.obj * g.obj := rfl

@[simp] theorem pow_obj (f : B.End) (n : ℕ) :
    (f ^ n).obj = f.obj ^ n := map_pow B.objEnd f n

@[simp] theorem natCast_obj (n : ℕ) :
    (n : B.End).obj = n := map_natCast B.objEnd n

@[simp] theorem intCast_obj (n : ℤ) :
    (n : B.End).obj = n := map_intCast B.objEnd n

@[simp] theorem one_fiber : (1 : B.End).fiber = 1 := rfl

@[simp] theorem mul_fiber (f g : B.End) : (f * g).fiber = f.fiber * g.fiber := rfl

@[simp] theorem pow_fiber (f : B.End) (n : ℕ) :
    (f ^ n).fiber = f.fiber ^ n := map_pow B.fiberEnd f n

@[simp] theorem natCast_fiber (n : ℕ) :
    (n : B.End).fiber = n := map_natCast B.fiberEnd n

@[simp] theorem intCast_fiber (n : ℤ) :
    (n : B.End).fiber = n := map_intCast B.fiberEnd n

end Hom

end OAI.NumberTheory.BSD.AC.Bundle
