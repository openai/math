module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ED.Pencil
public import OAI.NumberTheory.Langlands.ED.Framed.FrameBasic

/-!
# Frames on families

A gauge trivializes a family generically, in such a way that its arrows
are given by the evaluations of a framed point via an operator action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {k : Type} [Field k] [Algebra K0 k]
variable {R : Arith}

/-- Generic gauges, before identifying arrows. -/
structure Gauge (A : Diagram d R.B) (X : R.Bundle) where
  e (W : Width d) : IsoA (R.gen (A W)) X.gen

namespace Gauge

variable {A : Diagram d R.B} {X : R.Bundle} (g : Gauge A X)

/-- Arrow operator. -/
def op {W V : Width d} (a : Division.Arrow W V) : Mor X.gen X.gen :=
  (g.e W).inv ≫ₐ R.gen.map (A.map a) ≫ₐ (g.e V).hom

/-- Form at a width. -/
def lat (W : Width d) : Arith.Form X.gen :=
  (Arith.Bundle.form (A W)).reframe (g.e W)

/-- Based: the framing is rational at width zero. -/
def Based : Prop :=
  edist (g.lat 0) X.form < ⊤

variable {B : Type} [CommRing B] [Algebra k B]

/-- Gauge reads a framed point at an operator action. -/
def Reads (p : Framed k d B) (ρ : B → Mor X.gen X.gen) : Prop :=
  ∀ {W V} (a : Division.Arrow W V), g.op a = ρ (p.eval a)

end Gauge

/-- A framed presentation of a family on a bundle. -/
def Presents {B : Type} [CommRing B] [Algebra k B] (A : Diagram d R.B)
    (X : R.Bundle) (p : Framed k d B) (ρ : B → Mor X.gen X.gen) : Prop :=
  ∃ g : Gauge A X, g.Based ∧ g.Reads p ρ

end OAI.NumberTheory.Langlands.ED
