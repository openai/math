module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Detector
public import OAI.AlgebraicGeometry.ZilberPink.Period.PlusTate
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Predicate

/-!
# A criterion for uniform flag realization
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems Matrix
open Period Availability Nonstandard Transport

abbrev Starts (X : SystemData) := (Panel.tate _ _ 0).Map X.X.V
abbrev TateEndoMap (X : SystemData) := (Panel.tate _ _ 1).Map (X.X.V.tensor X.X.V.dual)

variable [Tangent.Current]

section
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]
variable {S : Scale} {X : InternalSystem} (x : Head X)

def Begin (g : Test S X) : Prop :=
  ∃ u : ★(Starts X), ☆u.Mono ∧
    ∀ (r : ★X.X.n) (s : ★Unit),
      Plain ☆(u.β r s) ∧ Accepted x g ✧(u.dR r s)

def Adjoin (g : Test S X) : Prop :=
  ∃ u : ★(TateEndoMap X), ☆u.Mono ∧
    ∀ (r : ★(X.X.n × X.X.n)) (s : ★Unit),
      Plain ☆(u.β r s) ∧ Accepted x g ✧(u.dR r s)

/-- Packet boundary. Given worlds with AutWorld and TwoAdic,
this criterion is used for internal good instruments of limited size. -/
def HasDetectors (X : InternalSystem) (t : Prop) : Prop :=
  ∃ d : ℕ, ∀ (S : Scale) x j, Stage S X x j →
    (∃ A, BaseConnection S.K.subtype X (tplace X x) A) ∧
    ∃ g : Test S X,
      Through x g ∧
      Begin x g ∧ (t → Adjoin x g) ∧
      ∀ m, HasPacket x j g d m
end

def Criterion (R : DegreeEstimates.Predicate) : Prop :=
  ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] (X : InternalSystem) (t : Prop),
    ☆X.X.Good → LimitedSize X → HasDetectors X t →
      R X ∧ (t → R ☆(SystemData.mk X.i X.X.plusTate))

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
