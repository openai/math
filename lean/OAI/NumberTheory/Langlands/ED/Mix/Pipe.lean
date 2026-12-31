module

public import OAI.NumberTheory.Langlands.ED.Mix.Template
public import OAI.NumberTheory.Langlands.ED.Mix.MixKernel

/-! # Mixed intersection cut with event -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

abbrev Probe (X : R.Bundle) := RelA X.gen X.gen

def relDiag (I : Type) [Fintype I] (X : R.Bundle) (p : Probe X) : Probe (copies I X) :=
  ∑ i : I,
    (R.gen.map (bipro.proj (fun _ => X.inB) i)).asRel ≫ᵣ p ≫ᵣ
      (R.gen.map (bipro.incl (fun _ => X.inB) i)).asRel

variable [Division] {d e : Type} [Fintype d] [Fintype e]

structure Pipe (L : Shape d e) (R : Arith) where
  X : RelDiagram d R
  Y : RelDiagram e R
  p : Probe ((X 0).tensor (Y 0))
  c : Probe ((X (up L.left)).tensor (Y 0))

namespace Pipe

variable {L : Shape d e} (D : Pipe L R) (T : Pattern L)

abbrev s := (D.X 0).tensor (D.Y 0)
abbrev m := (D.X (up L.left)).tensor (D.Y 0)
abbrev t := (D.X (up L.left)).tensor (D.Y (up L.right))
abbrev middle := copies T.N D.m

def first : RelA (copies Bool D.s).gen (D.middle T).gen :=
  relMatrix D.s D.m fun k j => (tRight _).relMap (D.X.rel (T.f k j))

def second : RelA (D.middle T).gen (copies Bool D.t).gen :=
  relMatrix D.m D.t fun i k => (tLeft _).relMap (D.Y.rel (T.g i k))

def cut : (D.middle T).Cut :=
  (relDiag Bool D.s D.p ≫ᵣ D.first T).range ⊓ (relDiag T.N D.m D.c).ker ⊓ (D.second T).ker

@[instance_reducible]
def plain (L : Shape d e) (X : RelDiagram d R) (Y : RelDiagram e R) : Pipe L R :=
  ⟨X, Y, (aid _).asRel, 0⟩

end Pipe

end OAI.NumberTheory.Langlands.ED.Mix
