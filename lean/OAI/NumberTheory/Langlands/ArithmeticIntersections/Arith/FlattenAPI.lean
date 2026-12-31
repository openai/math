module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening.Flatten
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Combining successive limits

Here the wide and trim variants are kept separate: a priori it is not
the case that combining with intermediate trimming gives the same
**unrestricted** limit.

We assume the outer ultrafilter countably incomplete as in the paper.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class FlattenAPI : Prop where
  wide {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)} [U.CI]
      {R : ∀ i, J i → Arith} {T : I → Arith} {S S' : Arith}
      (l : ∀ i, ALim (V i) (R i) (Map.id (T i)))
      (k : ALim U T (Map.id S))
      (w : ALim (U.bind V) (fun ij => R ij.1 ij.2) (Map.id S')) :
    ∃ m : Map S S', m.IsEquiv ∧
      Nonempty (Flattening (fun i => (l i).pass) k.pass w.pass m)
  /-- Inner limits may be unrestricted, trimmed, or in between. -/
  trim {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)} [U.CI]
      {R : ∀ i, J i → Arith} {T : I → Arith} {S S' : Arith}
      {Tw : I → Arith} {Sw S'w : Arith}
      {t : ∀ i, Map (T i) (Tw i)} {s : Map S Sw} {s' : Map S' S'w}
      [IsDense S] [Trimmed S] [IsDense S'] [Trimmed S']
      (l : ∀ i, ALim (V i) (R i) (t i))
      (k : ALim U T s)
      (w : ALim (U.bind V) (fun ij => R ij.1 ij.2) s') :
    ∃ m : Map S S', m.IsEquiv ∧
      Nonempty (Flattening (fun i => (l i).pass) k.pass w.pass m)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
