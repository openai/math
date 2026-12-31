module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.HilbRep.Attains
public import OAI.NumberTheory.Langlands.FundamentalCurve.Runner

/-!
# Exact renewal step

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology


section exact

variable [Division] {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {I : Type} {U : UFrame I} {R : Arith} [Full R]
variable {S : Arith} [Full S] {L : PrimePlaces R} {m : PrimeMotion L G}
variable {P : I → R.N} {p : Passage U (fun _ => R) S}
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}

/-- Presentation of the reference, with lifts at the base width. -/
structure Root (b : Bridge p (fun i => R.ofN (P i)) Q) (F : Test Q d V) where
  X : I → RelDiagram d R
  landing : Landing p X F.A
  lift : ∀ E, MeasurableSet E →
    let a := (landing.bridge 0).tensor b
    ∃ u, a.Lifts a u (project F.m E)

/-- No more losses. -/
structure Stable (M : Model q d V) (s : Scalar S) (r : Label (Q ⊗ₒ Q) (Rotation V))
    (F : Test Q d V) (b : Bridge p (fun i => R.ofN (P i)) Q)
    (m : PrimeMotion L G) (v : Place R) : Prop extends Ready M s r F where
  lift : ClearCutLift b r
  root : Nonempty (Root b F)
  fits : ∃ D : Rod m P d (Columns q d V), ∃ ν, Fits M s r F b v 0 1 D ν

end exact

/-- Stable data in a runner with EC target suffice for attainment. -/
structure Exact [Division] : Prop where
  attains
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        [MeasurableSpace V] [BorelSpace V] {q : TimeMode G} {d : Type} [Fintype d] [Nonempty d]
      {M : Model q d V} {I : Type} {U : UFrame I} [U.CI] {R : Arith} [Full R]
      {L : PrimePlaces R} {m : PrimeMotion L G} {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}
      {sR : Scalar R} {S : Arith} [Full S] {L' : PrimePlaces S} {m' : PrimeMotion L' G}
      {tape' : Tape L' ℓ} {l' : tape'.Label G} {s : Scalar S}
      {P : I → R.N} {p : Passage U (fun _ => R) S} {k : Map R S}
      {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
      {b : Bridge p (fun i => R.ofN (P i)) Q} {v : Place R}
      (scopeR : R.DescentScope) (scopeS : S.DescentScope)
      (runner : ScalarRunner p k l m sR l' m' s)
      (stable : Stable M s r F b m v) :
    (m'.heightRep s false).Attains q (Fintype.card d)

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
