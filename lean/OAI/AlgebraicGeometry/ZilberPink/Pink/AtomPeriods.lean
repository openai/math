module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PeriodTile
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeriodChartLaws
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Purity
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Shear
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Correspondence

/-!
# Interface: period systems on atoms, and domain transfer

For each criterion Q on period systems that is closed under pairing:
if we can produce needed atomic systems (here, pure atoms and Jacobi
atoms) satisfying Q, then we'll get bridges from any mixed Shimura
variety to tiles that are `Ready` for Q.

For Q we will use an anchor condition from the generation argument,
such that tiles ready for Q work for the subsequent period-based
endpoint.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Period AG DegreeEstimates

attribute [local instance 100] LieRing.ofAssociativeRing

variable (Q : Qualification)

/-- Availability of atoms. -/
structure Atoms : Prop where
  prime (s : System) (m : PointedDomain) (hp : m.Prime) :
    ∃ (K : m.Level) (i : FI) (X : AffineSystem i), X.Good ∧ Q X ∧ Purity X ∧
      ∃ e, PeriodChartLaws (m.proj s K) X e
  jac (s : System) (S : Shear) :
    ∃ m : PointedDomain, S.Realized m ∧
      ∃ (K : m.Level) (i : FI) (X : AffineSystem i),
        X.Good ∧ X.HasTate ∧ Q X ∧ Purity X ∧ ∃ e, PeriodChartLaws (m.proj s K) X e

/-- Target of domain transfer. -/
def Transfers : Prop :=
  ∀ {S : Type} [Var S] {special : Set S → Prop} {cm : Set S}, IsMixed S special cm →
    SpecialSpec special ∧
    Transfer special (fun b => Ready Q b.T) ∧
    ∀ [QForm S], (∀ x ∈ cm, QPt x) →
      (∀ W, special W → Defined W) ∧
      Transfer special (fun b => Ready Q b.T ∧ Defined b.Q)
