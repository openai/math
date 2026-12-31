module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeatedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ballot

/-! # Vertical renewal with carriage: ambient setting

Like `SeatedAPI`, with `ScalarBallot` in place of `ScalarRunner`.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED

class BallotAPI [Division] : Prop where
  many
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
      {p : Passage U (fun _ => R) S} {f : Map R S}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
      [R.NeutralTensor]
      {d : Type} [Fintype d]
      [U.CI] (h : ScalarBallot p f l m s l' m' s')
      {κ : Type} [Countable κ]
      (D : κ → Raise I m false d)
      (hd : ∀ k, (D k).Valid p s')
      (v : Place R) (c : I → ℝ) (hv : ∀ k, (D k).v = v) (hc : ∀ k, (D k).c = c) :
    ∃ (J : Padding I m false) (F : κ → Parade Q L G d)
      (a : ∀ k, Seated p m false l l' (c + J.c)
        (fun i => ((D k).X i).tensor (J.J i)) (F k)),
      J.Valid p v ∧ (∀ k, (D k).Renews p l' m' s' (F k)) ∧
      ∀ k b W V, ((a k).seat W).Carries ((a b).seat V) v

theorem BallotAPI.seated [Division] [BallotAPI] [SetupPricesAPI] :
    SeatedAPI where
  many r := BallotAPI.many r.ballot

end OAI.NumberTheory.Langlands.FundamentalCurve
