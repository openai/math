module

public import OAI.NumberTheory.Langlands.ED.FieldPass
public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixing.FlatMixOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ED
open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}
  {d : Type} [Fintype d]
  {A : ∀ i, Diagram d (R i).B} {B : Diagram d S.B}

namespace FieldPass

def landing [LiftRules p] (h : FieldPass p A B) :
    Landing p (fun i => (A i).graph) B where
  bridge := h.bridge
  lifts f := by
    erw [← (h.map f).eq_mor]
    exact Bridge.lifts_mor ..

variable {J : I → Type} {V : ∀ i, UFrame (J i)}
  {T : ∀ i, J i → Arith}
  {q : ∀ i, Passage (V i) (T i) (R i)}
  {w : Passage (U.bind V) (fun ij => T ij.1 ij.2) S}

def flatLanding [LiftRules p] (h : FieldPass p A B) (g : FlatMixing q p w)
    {X : ∀ i j, RelDiagram d (T i j)}
    (l : ∀ i, Landing (q i) (X i) (A i)) :
    Landing w (fun ij => X ij.1 ij.2) B where
  bridge W := g.bridge (fun i => (l i).bridge W) (h.bridge W)
  lifts f := by
    erw [← (h.map f).eq_mor]
    exact g.lifts _ _ _ _ _ (fun i => (l i).lifts f)

end FieldPass
end OAI.NumberTheory.Langlands.ED
