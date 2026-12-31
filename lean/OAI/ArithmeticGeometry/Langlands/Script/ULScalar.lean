module

public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ULScalarBase
public import OAI.ArithmeticGeometry.Langlands.Script.StageCat
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor

/-!
# Tensor scalar action on measured ultralimits
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

open ED
open scoped Ac

section

universe u v

variable {I : Type u} {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Scalar (C i)]
variable {U : UFrame I} (P : ULPlan U C) [Serre.Available.{max u v}]

namespace Scalar

variable [∀ i, Tensor (C i)] [∀ i, TensorScalar (C i)]
variable [P.full.MulClosed] [P.full.UnitClosed] [P.Monoidal]

instance : TensorScalar P.cat where
  right X Y a := by
    rw [← map_op P, ← P.map_whiskerRight]
    refine Eq.trans (congrArg (P.map _ _) (funext fun i => ?_)) (map_op P (X ⊗ₒ Y) a)
    exact TensorScalar.right (X.rep i) (Y.rep i) a
  left X Y a := by
    rw [← map_op P, ← P.map_whiskerLeft]
    refine Eq.trans (congrArg (P.map _ _) (funext fun i => ?_)) (map_op P (X ⊗ₒ Y) a)
    exact TensorScalar.left (X.rep i) (Y.rep i) a

end Scalar

end

namespace StageCat

variable {I : Type} [Serre.Available.{0}]

/-- Ranked ultralimit as a Script stage category. -/
@[instance_reducible] def rank (U : UFrame I) (c : I → StageCat) : StageCat where
  cat := (U.ranked (fun i => (c i).cat)).cat

end StageCat

end OAI.ArithmeticGeometry.Langlands.Script
