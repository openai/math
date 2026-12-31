module

public import OAI.ArithmeticGeometry.Langlands.Script.Scalar
public import OAI.NumberTheory.Langlands.ULPlan.Map

/-!
# Scalar action on measured ultralimits
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

open ED
open scoped Ac

universe u v

variable {I : Type u} {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Scalar (C i)]
variable {U : UFrame I} (P : ULPlan U C) [Serre.Available.{max u v}]

namespace Scalar

private def rawOp (X : P.cat) : K0 →+* Mor X X where
  toFun a := P.map X X (fun i => op (X.rep i) a)
  map_zero' := by simp
  map_one' := by simp_rw [map_one]; exact P.map_aid X
  map_add' a b := by simp_rw [map_add]; exact P.map_add ..
  map_mul' a b := by simp_rw [map_mul]; exact P.map_seq ..

private theorem raw_natural (a : K0) (X Y : P.cat)
    (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y f ≫ₐ rawOp P Y a = rawOp P X a ≫ₐ P.map X Y f := by
  change P.map X Y f ≫ₐ P.map Y Y _ = P.map X X _ ≫ₐ _
  rw [← ULPlan.map_seq, ← ULPlan.map_seq]
  simp_rw [natural]

@[no_expose] instance : Scalar P.cat where
  op := rawOp P
  natural f a :=
    (P.natural (AF.id P.cat) (AF.id P.cat) (fun X => rawOp P X a) (raw_natural P a) f).symm

theorem map_op (X : P.cat) (a : K0) :
    P.map X X (fun i => op (X.rep i) a) = op X a := (rfl)
theorem map_smul (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) (a : K0) :
    P.map X Y (fun i => a • f i) = a • P.map X Y f := by
  rw [smul_mor, ← map_op P, ← ULPlan.map_seq]
  rfl

end Scalar

end OAI.ArithmeticGeometry.Langlands.Script
