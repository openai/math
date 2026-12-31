module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-! # Samples of component evaluations recovering a target evaluation -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}

/-- A lift of an evaluation to an ultrafilter of component evaluations along U
ignoring asymptotically nullsets. -/
structure Sample (br : PlaceBridge p v w) (e : w.Eval) where
  V : UFrame (Σ i, (v i).Eval)
  proj : Tendsto Sigma.fst V.f U.f
  len {A : ∀ i, (R i).Bundle} {B : S.Bundle} (q : Bridge p A B) (a b : ℝ)
      (X : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    Tendsto (fun z => z.2.len (X z.1).obj) V.f (𝓝 (e.len (br.win q a b X).obj))
  ignore (Z : ∀ i, Set (v i).Eval) :
    Tendsto (fun i => (v i).law (Z i)) U.f (𝓝 0) →
      ∀ᶠ z in V.f, z.2 ∉ Z z.1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
