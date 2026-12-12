module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomain
public import OAI.AlgebraicGeometry.ZilberPink.AG.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Period.System

/-!
# Geometric certification of a period system

We eventually use periods on products of certain atoms, each situated on
an open of a Shimura variety. Here is our criterion on a period system
(`PeriodChartLaws`): in addition to identifying the base as such an open, we ask
for an algebraicity condition on CM points, and for the Hodge structures
to be given by a representation of the Shimura datum. The latter regards
only rational Betti coordinates. We allow a choice of lift depending on
the marking.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Period AG Set

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : PointedDomain} {Y : Type} {i : FI}

/-- The `Hodge` realization; flag/fiber/purity APIs don't depend on
any continuous choice of lift or any compatibility between transport
and lift. Note the inverse in `action`: this switches conventions
(Pink vs Periods release). -/
def Tuning (proj : m.dom → Y) (X : AffineSystem i) (e : X.base → Y)
    (ρ : m.P.Rep X.n) : Prop :=
  ∀ s : X.H.Mark, ∃ x, proj x = e ⟨X.place s, _, rfl⟩ ∧
    ∀ t, (X.V.fiber s).action t = ρ.rep (m.h x t⁻¹)

/-- Geometric certification. -/
structure PeriodChartLaws [Var Y] (proj : m.dom → Y) (X : AffineSystem i)
    (e : X.base → Y) : Prop where
  emb [Fact (ZLC X.base)] : OpenImm e
  cm (z : X.base) (x : m.dom) : proj x = e z → (m.h x).Toric → QPt z.val
  tuned : ∃ ρ : m.P.Rep X.n, Function.Injective ρ ∧ Tuning proj X e ρ
