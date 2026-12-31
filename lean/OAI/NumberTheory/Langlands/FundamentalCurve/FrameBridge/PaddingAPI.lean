module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Input
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup

/-!
# Padding and normalization interface

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

class PaddingAPI [Division] : Prop where
  /-- Normalize rank (using arbitrary positive-rank neutral padding) or
  apply the padding resulting from renewal. -/
  pad
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        [MeasurableSpace V] [BorelSpace V] {q : TimeMode G} {d : Type} [Fintype d] [Nonempty d]
      {M : Model q d V} {I : Type} {U : UFrame I} {R : Arith} [Full R]
      {L : PrimePlaces R} {m : PrimeMotion L G} {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}
      {S : Arith} [Full S] {s : Scalar S} {P : I → R.N} {p : Passage U (fun _ => R) S}
      {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
      {b : Bridge p (fun i => R.ofN (P i)) Q} {v : Place R} {ε ρ : ℝ} {ν : Measure (Pair q d V)}
      {D : Rod m P d (Columns q d V)}
      (h : l.RunSetup m) (hF : Ready M s r F) (fit : Fits M s r F b v ε ρ D ν) :
    ((∀ c : ℝ, 0 < c → ∃ N : R.Bundle, N.Neutral ∧ N.rank = c) →
      ∃ D' : Rod m P d (Columns q d V), Fits M s r F b v ε 1 D' ν) ∧
    ∀ J : Padding I m false, J.Valid p v →
      ∃ D' : Rod m P d (Columns q d V), D'.shift = D.shift + J.c ∧
        D'.X = (fun j i => (D.X j i).tensor (J.J i)) ∧
        Fits M s r F b v ε ρ D' ν

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
