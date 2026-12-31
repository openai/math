module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentBoost

/-!
# Reduction to a boosted runner
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

/-- Main step to be proved after arithmetic base change. -/
structure Interior [Division] : Prop where
  attains
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        [MeasurableSpace V] [BorelSpace V] {q : TimeMode G} {d : Type} [Fintype d] [Nonempty d]
      {M : Model q d V} {I : Type} {U : UFrame I}
      [U.CI]
      {R : Arith} [Full R] [Trimmed R] {L : PrimePlaces R} {m : PrimeMotion L G}
      {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}
      {s : Scalar R}
      {T W : Arith} [Full T] [Trimmed T] {j : Map T W} {sT : Scalar T}
      {a : ALim U (fun _ => R) j}
      {P : I → R.N} {Q : T.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
      {b : Bridge a.pass (fun i => R.ofN (P i)) Q} {v : Place R}
      {S : Arith} [Full S] [Trimmed S] {L' : PrimePlaces S} {m' : PrimeMotion L' G}
      {tape' : Tape L' ℓ} {l' : tape'.Label G} {s' : Scalar S}
      (ec : ∃ Λ, R.EC Λ) (ec' : ∃ Λ, S.EC Λ)
      (many : ∃ v : ℕ → Place R, Pairwise fun i j => (v i).Coprime (v j))
      (sizes : ∀ c : ℝ, 0 < c → ∃ N : R.Bundle, N.Neutral ∧ N.rank = c)
      (hT : ∀ x, a.pass.unit.mor a.pass.unit (fun _ => s x) = sT x)
      (boost : RunnerBoost a.pass l m s sT l' m' s')
      (input : Input M sT r F b m v) :
    (m'.heightRep s' false).Attains q (Fintype.card d)

theorem Interior.api [Division] [BoostAPI] [AttainDescentAPI] (proof : Interior) : API where
  attains_ec a _ _ _ _ _ _ ec many sizes h hs hT input := by
    obtain ⟨S,L',tape',l',m',s',ec',⟨boost⟩⟩ := BoostAPI.exists_boost h hs a hT
    have := h.trimmed
    have := ec'.choose_spec.full
    have := ec'.choose_spec.trimmed
    exact AttainDescentAPI.attains ec boost.runner
      (proof.attains ec ec' many sizes hT boost input)

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
