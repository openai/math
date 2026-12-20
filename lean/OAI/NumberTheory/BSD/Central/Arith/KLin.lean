module

public import OAI.NumberTheory.BSD.Central.Arith.End
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.C03.Tensor

/-! # Compatible scalar actions in an arithmetic category

In the tensor version, a scalar action on the arithmetic unit
induces scalar actions on C and G, compatible with tensor and
the generic-fiber functor. We package the action at all levels.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.AC

structure KLin (A : AC) [A.Tensor] (K : Type*) [Semiring K] where
  C : A.C.KLin K
  G : A.G.KLin K
  linear : A.η.Linear C.toScalars G.toScalars

namespace KLin

variable {A : AC} [A.Tensor] {K K' : Type*} [Semiring K] [Semiring K']

theorem push_eq (k : A.KLin K) :
    A.η.pushKLin k.C = k.G :=
  A.η.pushKLin_eq k.C k.G k.linear

theorem ext {k k' : A.KLin K} (h : k.C = k'.C) : k = k' := by
  have g : k.G = k'.G := by rw [← push_eq, ← push_eq, h]
  cases k; cases k'
  cases h; cases g; rfl

theorem ext_unit {k k' : A.KLin K} (h : k.C.map A.C.unit = k'.C.map A.C.unit) :
    k = k' := ext (Stage.KLin.ext_unit h)

def ofC (k : A.C.KLin K) : A.KLin K where
  C := k
  G := A.η.pushKLin k
  linear := A.η.linear_pushKLin k

@[simp] theorem ofC_C (k : A.C.KLin K) : (ofC k).C = k := rfl

@[simp] theorem ofC_eq (k : A.KLin K) : ofC k.C = k := ext rfl

def ofUnit (ρ : K →+* A.C.unit.End) : A.KLin K :=
  ofC (Stage.KLin.ofUnit ρ)

@[simp] theorem ofUnit_map (ρ : K →+* A.C.unit.End) :
    (ofUnit ρ).C.map A.C.unit = ρ :=
  Stage.KLin.ofUnit_map _

@[simp] theorem ofUnit_unit (k : A.KLin K) :
    ofUnit (k.C.map A.C.unit) = k :=
  ext_unit (ofUnit_map _)

variable (k : A.KLin K)

def restrict (φ : K' →+* K) : A.KLin K' where
  C := k.C.restrict φ
  G := k.G.restrict φ
  linear := k.linear.restrict φ

@[simp] theorem restrict_C (φ : K' →+* K) :
    (k.restrict φ).C = k.C.restrict φ := rfl

@[simp] theorem restrict_G (φ : K' →+* K) :
    (k.restrict φ).G = k.G.restrict φ := rfl

theorem gen_scalar (B : A.Bundle) (r : K) :
    B.gen B (k.C.map B.obj r) = k.G.map B.fiber r :=
  k.linear.rel_scalar B.link r

def map (B : A.Bundle) : K →+* B.End where
  toFun r := ⟨k.C.map B.obj r, k.G.map B.fiber r, k.gen_scalar B r⟩
  map_zero' := Bundle.Hom.ext (map_zero (k.C.map B.obj))
  map_one' := Bundle.Hom.ext (map_one (k.C.map B.obj))
  map_add' r s := Bundle.Hom.ext (map_add (k.C.map B.obj) r s)
  map_mul' r s := Bundle.Hom.ext (map_mul (k.C.map B.obj) r s)

variable {B D : A.Bundle}

@[simp] theorem map_obj (B : A.Bundle) (r : K) :
    (k.map B r).obj = k.C.map B.obj r := rfl

@[simp] theorem map_fiber (B : A.Bundle) (r : K) :
    (k.map B r).fiber = k.G.map B.fiber r := rfl

@[simp] theorem restrict_map (φ : K' →+* K) (B : A.Bundle) :
    (k.restrict φ).map B = (k.map B).comp φ := rfl

theorem integral_scalar (B : A.Bundle) (r : K) :
    B.Integral B (k.G.map B.fiber r) := (k.map B r).integral

theorem comm (f : B ⟶ᵦ D) (r : K) :
    f ∘ᵦ k.map B r = k.map D r ∘ᵦ f :=
  Bundle.Hom.ext (k.C.comm f.obj r)

def act (r : K) (f : B ⟶ᵦ D) : B ⟶ᵦ D :=
  k.map D r ∘ᵦ f

@[simp] theorem act_obj (r : K) (f : B ⟶ᵦ D) :
    (k.act r f).obj = k.C.act r f.obj := rfl

@[simp] theorem act_fiber (r : K) (f : B ⟶ᵦ D) :
    (k.act r f).fiber = k.G.act r f.fiber := rfl

theorem gen_act (r : K) (f : B.obj ⟶ₒ D.obj) :
    B.gen D (k.C.act r f) = k.G.act r (B.gen D f) :=
  (k.act r (B.ofObj D f)).gen_obj

theorem integral_act (r : K) {f} (hf : B.Integral D f) :
    B.Integral D (k.G.act r f) := (k.act r hf.lift).integral

end KLin

end OAI.NumberTheory.BSD.AC
