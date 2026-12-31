module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalTensor

/-!
# Formal bundle tensor functor on neutral bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [SlopeTensor R] [NeutralTensor R] (v : R.Place) [v.Central]

/-- Formal functor restricted to neutral bundles. Like `R.nInclT.seq v.formalT`
but mul constraint definitionally `v.formalMul`, unit constraint `refl`. -/
@[instance_reducible] def formalN : TFun R.N (FB v.Tors) :=
  R.nSub.restrictT v.formalT

theorem evlen_formalN (e : Langlands.Eval v.Tors) (X : R.N) :
    evlen e (win 1 (v.formalN X)) = Langlands.len R.N X := by
  let e' : v.Eval := e
  change e'.length (v.tailT 1 (R.nObj X)) = R.rank (R.nGen X)
  rw [eval_tailT, max_eq_left zero_le_one, one_mul]
  exact R.rank_iso (R.nGenericIso.app X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
