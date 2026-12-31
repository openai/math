module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Arrives
public import OAI.NumberTheory.Langlands.ED.Pencil

/-! # Passing diagrams through arithmetic limits -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ED
open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}
  {d : Type} [Fintype d]

/-- A field of diagrams passes along a limit (all arrows). -/
structure FieldPass (p : Passage U R S)
    (A : ∀ i, Diagram d (R i).B) (B : Diagram d S.B) where
  bridge (W : Width d) : Bridge p (fun i => A i W) (B W)
  map {W V} (f : Division.Arrow W V) :
    (bridge W).Arrives (bridge V) (fun i => (A i).map f) (B.map f)

section
variable (p : Passage U R S) (A : ∀ i, Diagram d (R i).B)
  (u : ∀ W, UI U (fun i => A i W))

/-- Limit diagram. -/
def fieldLim : Diagram d S.B where
  obj W := p.lim (u W)
  map {W V} f := (p.bridge (u W)).morB (p.bridge (u V)) (fun i => (A i).map f)

/-- Canonical bridges. -/
def fieldPass : FieldPass p A (fieldLim p A u) where
  bridge W := p.bridge (u W)
  map _ := rfl

end

end OAI.NumberTheory.Langlands.ED
