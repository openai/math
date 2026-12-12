module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Atlas
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Forms

/-!
# Interface for pure descent

The `PureDescent` theorem, expressed as a typeclass.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG

variable {s : PureDomain}

/-- A good model over qbar for pure descent. -/
structure HasPeriodAtlas (V : PeriodQuotient s) [QForm V.X] : Prop where
  cm (d) : d ∈ s.cm → QPt (V.p d)
  atlas : Nonempty (Atlas V)
  forms : Nonempty (Forms V)

/-- Pure descent. -/
class PureDescent : Prop where
  main {s : PureDomain} (V : PeriodQuotient s) : HasHeckeForms V → ∃ _ : QForm V.X, HasPeriodAtlas V

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
