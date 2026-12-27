module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Letter


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace Filter

variable {K : Type} [Field K] [NumberField K] (F : Frame K)

structure Recovery : Prop where
  /-- Enumeration. -/
  town : TownResult F
  /-- Availability of certified samples. -/
  route : RouteResult F
  /-- Read good polynomials from certified samples. -/
  stamp : StampResult F
  /-- Complete delivery including bad places. -/
  letter : LetterResult F
  /-- Thus with no bad set input: take S to be the places over
  rational primes through max(2, log X). Take T the degree-one places
  in the interval (X, X + √X log² X]. Eventually the guarantee holds,
  simultaneously for all queries, even with errors up to fraction θ. -/
  full (g θ) (hθ : RangeOK g θ) (A : Points K) (ha : A.IsAV) (hd : A.dim = g) :
    ∀ᶠ X : ℝ in atTop,
      ∀ S, Prefix F X S → ∀ T, Full F X T →
        Safe F S A ∧ Above F S 2 ∧ Cert F g S T θ ∧
        ∀ y, ErrOK F T θ y A → Delivered F g S T θ y A

def Goal (f : Framing) : Prop :=
  ∀ K [Field K] [NumberField K], Recovery (f K)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
