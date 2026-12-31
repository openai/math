module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# The sleeve geometry certification for running the relay

* `Treasury`: the local tests.
* `Bank`: summary conclusions, including acquisition along pencils.

Both work over all admissible ensembles (one or two years); we ask
for the checks of each layer over those same ensembles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [Grain] [Peaks] [PiecerAll]

class BeltTheory : Prop where
  belt [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Belt e.coupon

variable [Iron]

abbrev Funds (r : Role) : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble},
    p.OK → e.OK p → Funded e.coupon r

class RimFunds : Prop where
  funds : Funds .rim

class FlyFunds : Prop where
  funds : Funds .fly

class ArcFunds : Prop where
  funds : Funds .arc

class BridgeFunds : Prop where
  funds : Funds .bridge

class MateFunds : Prop where
  funds : Funds .mate

class WallFunds : Prop where
  funds : Funds .wall

class PoleFunds : Prop where
  funds : Funds .pole

class Treasury : Prop where
  rich [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Rich e.coupon

class Bank [Loom] : Prop where
  gold [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Gold e.coupon

theorem collect [BeltTheory] [RimFunds] [FlyFunds] [ArcFunds]
    [BridgeFunds] [MateFunds] [WallFunds] [PoleFunds] : Treasury where
  rich := by
    intro _ _ _ _ p e hp he
    have pay (r : Role) : Funded e.coupon r :=
      match r with
      | .rim => RimFunds.funds hp he
      | .fly => FlyFunds.funds hp he
      | .arc => ArcFunds.funds hp he
      | .bridge => BridgeFunds.funds hp he
      | .mate => MateFunds.funds hp he
      | .wall => WallFunds.funds hp he
      | .pole => PoleFunds.funds hp he
    exact {
      slot := fun {X} => (pay X.role).slot rfl
      pair := by
        intro X Y hX hY hne
        rcases le_total Y.rank X.rank with h | h
        · exact ((pay X.role).pair rfl h hX hY hne).1
        · exact ((pay Y.role).pair rfl h hY hX (Ne.symm hne)).2
      located := fun {X} => (pay X.role).located rfl
      roof := fun {x} => (pay (owner e.coupon.y.hall x.2)).roof rfl
      belt := BeltTheory.belt hp he
      hops := fun r => (pay r).hops }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Zinc.collect

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc
