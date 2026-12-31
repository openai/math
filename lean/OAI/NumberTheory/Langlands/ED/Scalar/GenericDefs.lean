module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.RelDiagram

/-! # Generic pencils -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections

variable {R : Arith} {d : Type} [Fintype d]

/-- The generic category as target for families. -/
def Scalar.generic (s : Scalar R) : Target R.G where
  scalar a X := tScalar (R.ηT.mapUnit (s a)) X
  short := ShortExactA

/-- A relational diagram gives a genuine pencil generically. -/
def Scalar.GenericPencil [Division] (s : Scalar R) (A : RelDiagram d R) : Prop :=
  ∃ m : ∀ {W V}, Division.Arrow W V → Mor (A W).gen (A V).gen,
    (∀ {W V} (f : Division.Arrow W V), A.rel f = (m f).asRel) ∧
    IsPencil s.generic Set.univ (d := d) ⟨fun W => (A W).gen, @m⟩

end OAI.NumberTheory.Langlands.ED
