module

public import OAI.NumberTheory.Langlands.ED.Pencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.AF.AFDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic

/-!
# Relational diagrams

Lightweight language shared with height renewals and alignment, following
Paper 2, Definition fc:alignment:renewal-data. Relations need not be
graphs, but after passing to limits they will recover graphs both in generic
fiber (PP) and in degree.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped Ac

variable [Division]

/-- Like a bundle diagram, but with arrows represented by relations. -/
structure RelDiagram (d : Type) [Fintype d] (R : Arith) where
  obj : Width d → R.Bundle
  rel : ∀ {W V}, Division.Arrow W V → RelA (obj W).gen (obj V).gen

variable {d d' : Type} [Fintype d] [Fintype d'] {R : Arith}

instance : CoeFun (RelDiagram d R) (fun _ => Width d → R.Bundle) := ⟨RelDiagram.obj⟩

/-- Take graphs of arrows. -/
def Diagram.graph (A : Diagram d R.B) : RelDiagram d R where
  obj := A
  rel f := (R.gen.map (A.map f)).asRel

/-- Substitute rows. -/
def RelDiagram.subst (A : RelDiagram d R) (L : Matrix d' d GaussRat) : RelDiagram d' R where
  obj W := A (W.pull L)
  rel f := A.rel (Division.pull L f)

/-- Post-compose with an additive map. -/
def RelDiagram.post (A : RelDiagram d R) {S : Arith} (m : R.AddMap S) : RelDiagram d S where
  obj W := m.bundle (A W)
  rel f := m.g.relMap (A.rel f)

/-- Tensor on right. -/
def RelDiagram.tensor (A : RelDiagram d R) (Y : R.Bundle) : RelDiagram d R where
  obj W := (A W).tensor Y
  rel f := (tRight Y.gen).relMap (A.rel f)

/-- Tensor on left. -/
def RelDiagram.weave (A : RelDiagram d R) (Y : R.Bundle) : RelDiagram d R where
  obj W := Y.tensor (A W)
  rel f := (tLeft Y.gen).relMap (A.rel f)

end OAI.NumberTheory.Langlands.ED
