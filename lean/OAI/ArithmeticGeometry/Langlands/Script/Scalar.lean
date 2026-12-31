module

public import OAI.NumberTheory.Langlands.ED.K0
public import OAI.NumberTheory.Langlands.ScalarRing

/-!
# Script: algebraic number scalars
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

open ED
open scoped Ac

class Scalar (C : Ac) where
  op (X : C) : K0 →+* Mor X X
  natural {X Y : C} (f : Mor X Y) (a : K0) :
    op X a ≫ₐ f = f ≫ₐ op Y a

class TensorScalar (C : Ac) [Tensor C] [Scalar C] : Prop where
  right (X Y : C) a : Scalar.op X a ▷ₐ Y = Scalar.op (X ⊗ₒ Y) a
  left (X Y : C) a : X ◁ₐ Scalar.op Y a = Scalar.op (X ⊗ₒ Y) a

namespace Scalar

variable {C : Ac} {X Y Z U : C}

section Tensor
variable [Tensor C] (k : K0 →+* Mor (tUnit C) (tUnit C))

@[instance_reducible] def ofUnit : Scalar C where
  op X := (tScalarHom X).comp k
  natural f a := tScalar_nat (k a) f

theorem tensorScalar_ofUnit : @TensorScalar C _ (ofUnit k) := by
  let := ofUnit k
  constructor
  · intro X Y a; exact (tScalar_tensor_left (k a) X Y).symm
  · intro X Y a; exact (tScalar_tensor_right (k a) X Y).symm

end Tensor

variable [Scalar C]

scoped instance : Module K0 (Mor X Y) :=
  Module.compHom _ (op Y)

scoped instance [Abel C] : Module K0 (El X) :=
  Module.compHom _ (op X)

scoped instance : Algebra K0 (Mor X X) where
  algebraMap := op X
  commutes' a f := (natural f a).symm
  smul_def' _ _ := rfl

theorem smul_mor (a : K0) (f : Mor X Y) :
    a • f = f ≫ₐ op Y a := rfl

theorem smul_mor' (a : K0) (f : Mor X Y) :
    a • f = op X a ≫ₐ f := (natural f a).symm

theorem smul_seq (a : K0) (f : Mor X Y) (g : Mor Y Z) :
    (a • f) ≫ₐ g = a • (f ≫ₐ g) := by
  simp only [smul_mor', Mor.seq_assoc]

theorem seq_smul (a : K0) (f : Mor X Y) (g : Mor Y Z) :
    f ≫ₐ (a • g) = a • (f ≫ₐ g) := by
  simp only [smul_mor, Mor.seq_assoc]

section
variable [Abel C]

theorem smul_act (a : K0) (f : Mor X Y) (x : El X) :
    (a • f : Mor X Y) x = a • f x := by
  rw [smul_mor, Mor.seq_apply]; rfl

theorem act_smul (a : K0) (f : Mor X Y) (x : El X) :
    f (a • x) = a • f x := by
  rw [← smul_act, smul_mor', Mor.seq_apply]; rfl

end

variable [Tensor C] [TensorScalar C]

theorem smul_tensor (a : K0) (f : Mor X Y) (g : Mor Z U) :
    (a • f) ⊗ₐ g = a • (f ⊗ₐ g) := by
  rw [smul_mor, smul_mor, ← TensorScalar.right, tMap_seq_tMap, Mor.seq_aid]

theorem tensor_smul (a : K0) (f : Mor X Y) (g : Mor Z U) :
    f ⊗ₐ (a • g) = a • (f ⊗ₐ g) := by
  rw [smul_mor, smul_mor, ← TensorScalar.left, tMap_seq_tMap, Mor.seq_aid]

end Scalar

end OAI.ArithmeticGeometry.Langlands.Script
