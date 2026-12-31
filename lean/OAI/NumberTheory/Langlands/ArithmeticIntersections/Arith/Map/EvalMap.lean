module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-!
# Restricting evaluations by an arithmetic map (definition)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} (m : Map R S) (v : Place R) (w : Place S)

/-- Function on evaluations. Use with matching places.
Defaults to a constant when some evaluation has no pullback. -/
def eval (e : w.Eval) : v.Eval :=
  open Classical in
  if h : ∀ f : w.Eval, ∃ g : v.Eval, ∀ X, v.IsLocal X → g.len X = f.len (m.c X)
  then (h e).choose else Classical.ofNonempty

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
