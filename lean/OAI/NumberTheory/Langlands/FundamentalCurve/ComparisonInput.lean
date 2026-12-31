module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder

/-!
# Comparing level systems: inputs

The two facts about horizontal systems of individual levels used in
the transition argument, besides the cover properties:

* From tangent pitch recovery: a comparison between actions determines
  motions at all common retained primes.
* From horizontal germ test: levels agreeing outside a sparse set have
  identical actions.

-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections TimeGroup

class ActionPitchAPI : Prop where
  pitch (B : Base) [B.Valid] [B.R.NeutralTensor]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
      [BorelSpace H] [IsCompactLie H]
      (m : PrimeMotion B.P G) (n : PrimeMotion B.P H)
      (f : TimeGroup G →ₜ* TimeGroup H) :
    m.IsLevel → n.IsLevel → TimePreserving f → n.D.comp f.toMonoidHom ≤ m.D →
    ∀ ⦃p⦄, p ∈ m.retained → p ∈ n.retained → ∀ e, f (m.alpha p e) = n.alpha p e

class SameLevelAPI : Prop where
  same (B : Base) [B.Valid] [B.R.NeutralTensor]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      (m n : PrimeMotion B.P G) :
    m.IsLevel → n.IsLevel → m.Transition n (.id _) → m.D = n.D

end OAI.NumberTheory.Langlands.FundamentalCurve
