module

public import OAI.NumberTheory.Langlands.ED.AnomalyDefs
public import OAI.NumberTheory.Langlands.ED.Width.WidthBlock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Degree at mixed widths

Variant of P2 `fc:probes:mixed` using Gaussian-rational rows. The degree
drop is a four-square contraction. We state this on arbitrary vertical
tests, allowing the application to renewed tapes.

Also record here a standard Euler computation at such widths on the
product of two horizontal families.
-/

public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped InnerProductSpace

class VH [Division] : Prop where
  rank {R : Arith} [R.Compatible] {s : Scalar R}
      {d e : Type} [Fintype d] [Fintype e] {D : Set (Width d)}
      {A : Diagram d R.B} {B : Diagram e R.B}
      (hs : s.Valid) (ha : s.Vertical D A) (hb : s.Horizontal B)
      (W : Width (d ⊕ e)) (hw : W.corner Sum.inl ∈ D) :
    brank (s.prod D Set.univ A B W) = brank (A (W.corner Sum.inl)) * brank (B 0)
  degree {R : Arith} [R.Compatible] {s : Scalar R}
      {d e : Type} [Fintype d] [Fintype e] {D : Set (Width d)}
      {A : Diagram d R.B} {B : Diagram e R.B}
      (hs : s.Valid) (ha : s.Vertical D A) (hb : s.Horizontal B)
      (hpos : 0 < brank (A 0))
      {ι : Type} [Fintype ι] (x : ι → d → GaussRat) (y : ι → e → GaussRat) :
    let X i := GaussRat.toComplex ∘ x i
    let Y i := GaussRat.toComplex ∘ y i
    bdeg (s.prod D Set.univ A B (∑ i, Width.offBlock (x i) (y i))) =
      brank (A 0) * bdeg (B 0) - brank (B 0) * ∑ i, ∑ j,
        (vgram D A (X i) (X j) * star (gram B (Y i) (Y j)) +
          s.vomega D A (X i) (X j) * star (s.homega B (Y i) (Y j))).re
  cross_degree {R : Arith} [R.Compatible] {s : Scalar R}
      {d e : Type} [Fintype d] [Fintype e]
      {A : Diagram d R.B} {B : Diagram e R.B}
      (hs : s.Valid) (ha : s.Horizontal A) (hb : s.Horizontal B)
      {ι : Type} [Fintype ι] (x : ι → d → GaussRat) (y : ι → e → GaussRat) :
    let X i := GaussRat.toComplex ∘ x i
    let Y i := GaussRat.toComplex ∘ y i
    bdeg (cross s.target A B (∑ i, Width.offBlock (x i) (y i))) =
      brank (A 0) * bdeg (B 0) + bdeg (A 0) * brank (B 0) +
        brank (A 0) * brank (B 0) * 2 *
          ∑ i, (⟪s.vec A (X i), s.vec B (Y i)⟫_ℂ).re

end OAI.NumberTheory.Langlands.ED
