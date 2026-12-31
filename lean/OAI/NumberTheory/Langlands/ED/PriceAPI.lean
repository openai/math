module

public import OAI.NumberTheory.Langlands.ED.Diagram.EMeterDefs
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-! # Event-specific meter assumptions for pricing -/

public section

namespace OAI.NumberTheory.Langlands.ED.Diagram
open ArithmeticIntersections
open scoped Ac

variable [Division] {S : Type} [MeasurableSpace S] {R : Arith} {d : Type} [Fintype d]

/-- Rank and price identity on a single event. -/
structure Priced (A : Diagram d R.B) (m : A.EMeter S) (E : Set S) : Prop where
  rank : brank ((A.slice m E) 0) = m.law.real E * brank (A 0)
  price (x : d → GaussRat) :
    (A.price m (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x) E).re * brank (A 0) =
      bdeg ((A.slice m E) (Width.sq x)) - bdeg ((A.slice m E) 0)

/-- Endomorphisms determined at zero. -/
@[expose] def EndAtZero (A : Diagram d R.B) : Prop :=
  ∀ ⦃f g⦄, A.Natural A Set.univ f → A.Natural A Set.univ g → f 0 = g 0 → f = g

end OAI.NumberTheory.Langlands.ED.Diagram

namespace OAI.NumberTheory.Langlands.ED
open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith}
  {d : Type} [Fintype d]
  {A : ∀ i, Diagram d (R i).B} {B : Diagram d S.B}

open Filter Topology

variable {M : I → Type} [∀ i, MeasurableSpace (M i)]
  {N : Type} [MeasurableSpace N]

structure PriceLimit (U : UFrame I)
    (A : ∀ i, Diagram d (R i).B) (B : Diagram d S.B)
    (m : ∀ i, (A i).EMeter (M i)) (n : B.EMeter N)
    (E : ∀ i, Set (M i)) (F : Set N) : Prop where
  law : Tendsto (fun i => (m i).law.real (E i)) U.f (𝓝 (n.law.real F))
  price (x : d → GaussRat) :
    let y := GaussRat.toComplex ∘ x
    Tendsto (fun i => ((A i).price (m i) y y (E i)).re) U.f
      (𝓝 ((B.price n y y F).re))

end OAI.NumberTheory.Langlands.ED
