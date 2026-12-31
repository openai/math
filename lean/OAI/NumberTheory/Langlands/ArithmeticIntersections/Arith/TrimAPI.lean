module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso

/-!
# Trimming API

A morphism inducing an equivalence on the coherent categories can be
thought of as exhibiting the source as a sub-system just on generic objects,
cuts and arrows. For a trimming use this together with density and trimmedness
of the source.

Here are the universal property and existence of trimmings.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Cardinal

/-- A morphism from a dense trimmed arithmetic factors over any less-generic model. -/
class TrimFactorAPI : Prop where
  factor {R T L : Arith} [IsDense R] [Trimmed R] [Coherent T]
    (m : Map R L) (s : Map T L) :
    s.c.IsEquiv → ∃ n : Map R T, Nonempty (MapIso (n.seq s) m)

/-- Trimming, with size bound. -/
class TrimAPI : Prop where
  trim (L : Arith) [Coherent L] :
    ∃ (T : Arith) (s : Map T L),
      s.c.IsEquiv ∧ s.Strong ∧ Coherent T ∧ IsDense T ∧ Trimmed T ∧
      ∀ κ, ℵ₀ ≤ κ → L.SizeLE κ → T.SizeLE κ

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
