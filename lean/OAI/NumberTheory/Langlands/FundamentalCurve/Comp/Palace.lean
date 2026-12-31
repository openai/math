module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-! Clearance on a primal tape, for its label. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith _root_.MeasureTheory

variable {E B : Base} {L : ℝ}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] [Fintype G]

variable {t : Tape B.P L} (l : t.Label G) {r : Nat.Primes}

structure Ward (sea : B.P.Eval r → G) (v : G → ℝ) (N : ℝ)
    (K : (w : ℝ) → (t.T w).Cut) : Prop where
  rank {w} : N ≤ w → (t.T w).rank - rk (K w) = N
  clear {w} : N ≤ w → (t.T w).Clear (K w)
  rad {p} : p ∈ t.uses → p ≠ r → ∀ {u w}, N ≤ u → u ≤ w →
    (t.radTG p u w).pull (K w) = K u
  invariant {w} : N ≤ w → ∀ e : Mor (t.T w).obj (t.T w).obj,
    (∀ I : Box L, ∀ s : Set G, let X := l.kernel w (I.bar (Set.toFinite s).measurableSet)
      ((t.T w).map _ e).push X ≤ X) →
    ((t.T w).map _ e).push (K w) ≤ K w
  transverse {w} (A : Profile G) : N + A.mass ≤ w →
    (t.T w).rank - rk (K w ⊓ l.kernel w A) = N + A.mass
  deposit {w} (I : Box L) (e : B.P.Eval r) : N ≤ w → ∀ {d : ℝ}, 0 ≤ d →
    d ≤ I.band.lower * (v (sea e) - I.age * logPrime r) →
    e.gap (B.P.sp r (-d) 0 _ (K w))
      (l.spKernel r w (-d) 0 (I.bar (measurableSet_singleton 1))) = 0

structure Palace (sea : B.P.Eval r → G) : Prop where
  continuous : Continuous sea
  uniform (i : G) : (B.P.law r).real {e | sea e = i} = 1 / Nat.card G
  ward {v : G → ℝ} {N} : 0 ≤ v → (∑ i, v i) = Nat.card G * N → ∃ K, Ward l sea v N K

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
