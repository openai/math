module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Money
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap

/-!
# Descending edge guards

Witnesses at Lie levels for raw-tape applications.
Spray descent: given point `x` and a point `x'` at q with the projected contact
law, one gets eroders with fiber inequalities along the orbit. This uses
that the stabilizers agree after projection (by the off-identity support
property). Cap descent: even the cap bound restricted to D at `x` gives a
true cap at q at the same price.

Plus a convenience assertion producing eroders backwards from plateaus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal


open FundamentalCurve.Contact TimeGroup

structure GuardDescent {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    (q : LieQuotient K) : Prop where
  cap {F G : Profile K} {x d} (f g : Profile q.G) :
    SealAt F G x d → Continuous F → Continuous G →
    (∀ z, f (TimeGroup.map q.proj z) = F z) →
    (∀ z, g (TimeGroup.map q.proj z) = G z) →
    ∃ U, Caps f g U ∧ U.fee (x.contactOn q.proj) ≤ ENNReal.ofReal d
  spray {F : Profile K} {Y X} (f : Profile q.G)
      (x : PlacePt K) {Z : Type} [TopologicalSpace Z] [T2Space Z]
      [MulAction (TimeGroup q.G) Z] [ContinuousSMul (TimeGroup q.G) Z] (x' : Z) :
    Spray F Y X → Continuous F →
    (∀ z, f (TimeGroup.map q.proj z) = F z) →
    GoodContact (stab q.G x') (x.contactOn q.proj) →
    ∃ U E, Erodes f U E ∧ Y x.pinPoint ≤ U.fiber x' x' ∧
      ∀ a, E.fiber x' (TimeGroup.map q.proj a • x') ≤ X (a • x).pinPoint
  plateau {F : Profile K} (f : Profile q.G)
      {Z : Type} [TopologicalSpace Z] [T2Space Z]
      [MulAction (TimeGroup q.G) Z] [ContinuousSMul (TimeGroup q.G) Z] (x' : Z)
      {v d e} :
    Plateau F v d e → 0 ≤ d → 0 ≤ e →
    (∀ z, f (TimeGroup.map q.proj z) = F z) →
    HasPeriod (stab q.G x') v.period →
    ∃ U E : Profile q.G,
      (∀ a z, 0 < E a → 0 < U z →
        E a + U z / scale (a * z⁻¹) ≤ f (a * z⁻¹)) ∧
      E.mass = d ∧ e ≤ U.fiber x' x' ∧
      ∀ a : TimeGroup q.G, d ≤ E.fiber x' (a • x')

class HaveGuardDescent : Prop where
  descend {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
      [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
      (q : LieQuotient K) :
    GuardDescent q

end OAI.NumberTheory.Langlands.BlochKato.TP
