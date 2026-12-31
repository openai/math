module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Allowed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Book

/-!
# Configurations (directed prices)

The movements in the convexity theorem and product formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Tensor (Format)

/-- For moving all ports in time, the small legs in apartments and their scores.
A real vector space. `I`, `J` index ports; `S` the moving small-leg sites.
-/
abbrev Config (I J S L : Type) :=
  (I → ℝ) × (J → ℝ) × (S → Plane) × (L → ℝ)

namespace Config

variable {I J S L N : Type} (x : Config I J S L)

abbrev tin := x.1
abbrev tout := x.2.1
abbrev coord := x.2.2.1
abbrev score := x.2.2.2

def format (F : Format S L) (a : S → Apt N) : Format (Book N) L :=
  F.map (fun i => (a i).site (x.coord i))

end Config

variable {C : Ac.{0}} [Tensor C] {N S L : Type}

abbrev Config.Runs (A B : Ports C) (f : L → Mor A.obj B.obj)
    (x : Config A.pos B.pos S L) :=
  ∀ i, Directed.Runs (A.retime x.tin) (B.retime x.tout) (f i)

/-- Price at a configuration. -/
abbrev Price.placed (p : Price C (RayStar N)) (A B : Ports C)
    [Finite L] (F : Format S L) (a : S → Apt N)
    (f : L → Mor A.obj B.obj) (x : Config A.pos B.pos S L) :=
  p.val (A.retime x.tin) (B.retime x.tout) (x.format F a) x.score f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
