module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap

/-!
# Window estimate and kernel source laws

The window estimate `transfer:window` (the bounds on heights and supports
are not needed here). Together with the *exact* projection law for actual
kernels in RowAPI this gives `transfer:crossing` (for its second assertion
use also that the family of output profiles has compact closure; right
translations needed for realignment vary in a compactum).

`source_good` allows feeding this data into the kernel theorem in particular.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Filter TimeGroup _root_.MeasureTheory
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

def Tape.Label.Window (l : t.Label G) (m : PrimeMotion P G) : Prop :=
  ∀ {w : ℝ}, 0 ≤ w → ∀ {K : Set (Profile G)}, IsCompact K →
    ∀ {C D : ℝ}, 0 < C → 0 < D →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop,
      ∃ E : (p : Nat.Primes) → P.Eval p → ℝ,
        (∀ p, Continuous (E p)) ∧
        (∀ p e, 0 ≤ E p e) ∧
        (∑ p ∈ returnWindow n (Icc (-C) C), ∫ e, E p e ∂P.law p) ≤ ε ∧
        ∀ p ∈ returnWindow n (Icc (-C) C), p ∈ m.retained →
          ∀ (e : P.Eval p), ∀ a b : ℝ, b - a ≤ D * deltaPrime p →
          ∀ f ∈ K ∪ (·.right (tauBack n)) '' K,
            e.gap (l.actual p w a b f) (l.spKernel p w a b f) ≤ E p e

class HaveTapeSource : Prop where
  result {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {l : t.Label G} {m : PrimeMotion P G} (h : l.Phase m) :
    l.Window m ∧ l.source.Good m.sample 1

variable [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}
variable [HaveTapeSource]

theorem Tape.Label.Phase.window (h : l.Phase m) : l.Window m :=
  (HaveTapeSource.result h).1

theorem Tape.Label.Phase.source_good (h : l.Phase m) : l.source.Good m.sample 1 :=
  (HaveTapeSource.result h).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections
