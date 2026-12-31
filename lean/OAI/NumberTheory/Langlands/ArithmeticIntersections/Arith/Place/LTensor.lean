module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.L
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalTensor
public import OAI.NumberTheory.Langlands.BFTensor
public import OAI.NumberTheory.Langlands.ImageTensor
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Bounded local arrows: tensor structure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [SlopeTensor R] (v : Place R) [v.Central]

@[instance_reducible] def formalBdT : TFun R.B (BF v.Tors) :=
  { v.formalT.seq (bdT _) with toAF := v.formalBd }

instance : Tensor v.L := v.formalBdT.imageTensor

@[instance_reducible] def atLT : TFun R.B v.L := v.formalBdT.toImageT

@[instance_reducible] def boundedT : TFun v.L (BF v.Tors) := v.formalBdT.fromImageT

theorem atL_tensor_map {X X' Y Y' : R.B} (f : Mor X X') (g : Mor Y Y') :
    v.atL.map (f ⊗ₐ g) = v.atL.map f ⊗ₐ v.atL.map g :=
  (v.formalBdT.tm_map f g).symm

theorem boundedT_mul (X Y : v.L) :
    v.boundedT.mul X Y = (bd _).iso (v.formalT.mul (v.ofL X) (v.ofL Y)) := by
  apply IsoA.ext
  exact Mor.aid_seq ((bd _).iso (v.formalT.mul (v.ofL X) (v.ofL Y))).hom

variable {v} {X X' Y Y' : v.L}

theorem bounded_tensor (f : Mor X X') (g : Mor Y Y') :
    v.bounded.map (f ⊗ₐ g) =
      (bd _).map (v.formalT.mul (v.ofL X) (v.ofL Y)).inv ≫ₐ
      v.bounded.map f ⊗ₐ v.bounded.map g ≫ₐ
      (bd _).map (v.formalT.mul (v.ofL X') (v.ofL Y')).hom := by
  change (v.boundedT.mul X Y).inv ≫ₐ _ ≫ₐ (v.boundedT.mul X' Y').hom = _
  rw [v.boundedT_mul, v.boundedT_mul]
  rfl

theorem HasBound.tensor {f : Mor X X'} {g : Mor Y Y'} {s t : ℝ}
    (hf : v.HasBound f s) (hg : v.HasBound g t) : v.HasBound (f ⊗ₐ g) (s+t) := by
  rw [HasBound, bounded_tensor]
  rw [show s+t = 0+((s+t)+0) by simp]
  exact (BF.bound_bd _).seq ((BF.Bound.tensor hf hg).seq (BF.bound_bd _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
