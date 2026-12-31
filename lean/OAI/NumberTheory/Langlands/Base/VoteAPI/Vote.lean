module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Groups
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks

/-! Realize finite evaluation events as actual sectors (API). -/

public section
namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

class VoteAPI : Prop where
  sectors {B : Base} [B.Valid] {v : B.R.Place}
    {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] [Nonempty ι]
    {s : v.Eval → ι} :
    Continuous s → (∀ i, 0 < v.law.real {e | s e = i}) →
    ∃ w : ι → B.R.Place, v.Groups w ∧ ∀ i e, e.Picks (w i) ↔ s e = i

end OAI.NumberTheory.Langlands.Base
