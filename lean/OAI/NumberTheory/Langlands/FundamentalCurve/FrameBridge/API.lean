module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.HilbRep.Attains

/-!
# Frame bridge interface

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

/-- Interface to attainment after conditioning the renewed frames. -/
class API [Division] : Prop where
  attains_ec
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        [MeasurableSpace V] [BorelSpace V] {q : TimeMode G} {d : Type} [Fintype d] [Nonempty d]
      {M : Model q d V} {I : Type} {U : UFrame I}
      [U.CI]
      {R : Arith} [Full R] {L : PrimePlaces R} {m : PrimeMotion L G}
      {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}
      {s : Scalar R}
      {T W : Arith} [Full T] [Trimmed T] {j : Map T W} {sT : Scalar T}
      (a : ALim U (fun _ => R) j)
      {P : I → R.N} {Q : T.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
      {b : Bridge a.pass (fun i => R.ofN (P i)) Q} {v : Place R}
      (ec : ∃ Λ, R.EC Λ)
      (many : ∃ v : ℕ → Place R, Pairwise fun i j => (v i).Coprime (v j))
      (sizes : ∀ c : ℝ, 0 < c → ∃ N : R.Bundle, N.Neutral ∧ N.rank = c)
      (h : l.RunSetup m) (hs : s.Valid)
      (hT : ∀ x, a.pass.unit.mor a.pass.unit (fun _ => s x) = sT x)
      (input : Input M sT r F b m v) :
    (m.heightRep s false).Attains q (Fintype.card d)

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
