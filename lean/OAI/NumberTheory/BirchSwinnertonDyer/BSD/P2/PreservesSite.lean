module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rule

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {P S Q T : Type*}
variable [GuardSite P S] [Edges S] [Triangles S]
variable [GuardSite Q T] [Edges T] [Triangles T]

/-- Compatibility of geometric tests. Used in transporting frame rules. -/
structure PreservesSite (p : P → Q) (s : S → T) : Prop where
  edge : ∀ ⦃x⦄, edge x → edge (s x)
  costPin : ∀ ⦃x y z⦄, costPin x y z → costPin (s x) (p y) (p z)
  costEdges : ∀ ⦃x y z⦄, costEdges x y z → costEdges (s x) (s y) (p z)
  covers : ∀ ⦃x y z⦄, covers x y z → covers (p x) (p y) (s z)
  side : ∀ ⦃x y z⦄, side x y z → side (s x) (p y) (p z)
  triangle : ∀ ⦃x y z⦄, Triangles.triangle x y z → Triangles.triangle (s x) (s y) (s z)

variable (P S) in
theorem PreservesSite.id : PreservesSite (id : P → P) (id : S → S) := by
  constructor <;> intros <;> assumption

variable {P' S' : Type*} [GuardSite P' S'] [Edges S'] [Triangles S']

theorem PreservesSite.trans {p : P → Q} {s : S → T} {q : Q → P'} {t : T → S'}
    (h : PreservesSite p s) (h' : PreservesSite q t) :
    PreservesSite (q ∘ p) (t ∘ s) where
  edge _ a := h'.edge (h.edge a)
  costPin _ _ _ a := h'.costPin (h.costPin a)
  costEdges _ _ _ a := h'.costEdges (h.costEdges a)
  covers _ _ _ a := h'.covers (h.covers a)
  side _ _ _ a := h'.side (h.side a)
  triangle _ _ _ a := h'.triangle (h.triangle a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
