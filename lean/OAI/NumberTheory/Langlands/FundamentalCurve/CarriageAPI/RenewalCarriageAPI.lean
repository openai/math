module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Runner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak

/-!
# Renewing countably many objects

With carriage of liftable arrows. For renewal of elliptic families
see `RenewalSeatedAPI`.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

class CarriageAPI : Prop where
  renew
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
      {p : Passage U (fun _ => R) S} {f : Map R S}
      {l : t.Label G} {m : PrimeMotion P G}
      {l' : t'.Label G} {m' : PrimeMotion Q G}
      [R.NeutralTensor]
      [U.CI] (h : Runner p f l m l' m')
      {κ : Type} [Countable κ]
      (v : Place R) (c : I → ℝ)
      (X : κ → I → m.H.Bundle) (r : κ → ℝ)
      (hX : ∀ k, Peaks U.f
        (Post.bundles (fun i => m.twist false v (c i)) (X k)) (fun _ => r k)) :
    ∃ (J : Padding I m false) (A : κ → Pennant Q L G)
      (a : ∀ k, RenewSeat p m false l l' (c + J.c)
        (fun i => (X k i).tensor (J.J i)) (A k)),
      J.Valid p v ∧ (∀ k, (A k).Valid l' m') ∧ (∀ k, (A k).shift = r k) ∧
      ∀ k b, (a k).Carries (a b) v

end OAI.NumberTheory.Langlands.FundamentalCurve
