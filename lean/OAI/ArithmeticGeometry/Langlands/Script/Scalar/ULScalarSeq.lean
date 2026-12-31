module

public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ULScalarBase
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ScalarPres

/-!
# Scalar action on admissible sequences
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

open ED
open scoped Ac

universe u v

variable {I : Type u} {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Scalar (C i)]
variable {U : UFrame I} (P : ULPlan U C)

namespace Scalar

private def seqOp (X : P.Seq) : K0 →+* Mor X X where
  toFun a := P.seqMor X X (fun i => op (P.eval i X) a)
  map_zero' := P.seqMor_ext fun i => map_zero (op (P.eval i X))
  map_one' := P.seqMor_ext fun i => map_one (op (P.eval i X))
  map_add' a b := P.seqMor_ext fun i => map_add (op (P.eval i X)) a b
  map_mul' a b := P.seqMor_ext fun i => map_mul (op (P.eval i X)) a b

@[no_expose] instance : Scalar P.Seq where
  op := seqOp P
  natural f a := P.seqMor_ext fun i => natural ((P.eval i).map f) a

theorem pres_eval (i : I) : Pres (P.eval i) := fun _ _ => rfl

theorem pres_q [Serre.Available.{max u v}] : Pres P.q :=
  fun X a => map_op P (P.q X) a

end Scalar

end OAI.ArithmeticGeometry.Langlands.Script
