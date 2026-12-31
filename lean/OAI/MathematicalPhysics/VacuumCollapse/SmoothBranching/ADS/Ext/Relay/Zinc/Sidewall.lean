module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetBank

/-!
# Localization for testing sleeve contacts

We use the coarse layer regions also when testing acquisition.
In particular, when moving in one layer we can exclude contacts
with sleeves of most other layers. Indeed, wherever the earlier
sleeve owes an answer, it is also within its corresponding region.
And when testing agreement (as in `Silver`), we can exclude even
more via the region check for the valuation itself.

See `Stagecast.Era`, `Facet.Bank`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block]

section

variable [Aperture] [Vista] [Bell] [Rider]
variable [Grain] [Peaks] [PiecerAll] [Iron]

structure Local [Zoom] (m : Coupon) (r : Role) : Prop where
  due {X : Token} {q} : X.role = r → Due m q X → r.region m.y.hall q.x.2
  score {X : Token} {d x} : X.role = r → X.Valid → -12 ≤ value m X d false x →
    r.region m.y.hall x.2

abbrev Sidewall (r : Role) : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble},
    p.OK → e.OK p → Local e.coupon r

class RimSide : Prop where
  position : Sidewall .rim

class FlySide : Prop where
  position : Sidewall .fly

class ArcSide : Prop where
  position : Sidewall .arc

class BridgeSide : Prop where
  position : Sidewall .bridge

class MateSide : Prop where
  position : Sidewall .mate

end

variable [Grain] [Peaks] [PiecerAll] [Iron] [Zoom] {m : Coupon} {X Y : Token}

/-- The test in the other order. -/
theorem ahead_of_le_rank (h : Y.rank ≤ X.rank) : Ahead m Y X := by
  intro _ w _ _ j hj t _ d
  exact ((lt_of_lt_of_le hj h).not_ge d.rank).elim

/-- No contact needed on a disjoint pair. -/
theorem Local.disjoint {s : Role} (loc : Local m s) (role : Y.role = s) (hne : s ≠ .pole)
    (hnw : s ≠ .wall)
    (h : Y.rank ≤ X.rank)
    (due : ∀ q, Due m q X → ¬ s.region m.y.hall q.x.2)
    (move : ∀ w, Step m X w → w.swing →
      ∀ t ∈ w.span, ¬ s.region m.y.hall (w.run t)) :
    PairTest m X Y ∧ PairTest m Y X := by
  subst s
  refine ⟨⟨fun dx dy => (due _ dx (loc.due rfl dy)).elim, ?_, fun _ hw => (hnw hw).elim⟩,
    ⟨fun dy dx => (due _ dx (loc.due rfl dy)).elim, ahead_of_le_rank h,
      fun hp => (hne hp).elim⟩⟩
  intro _ w hw hs j _ t ht dy
  have inside := loc.due rfl dy
  exact (move _ hw hs _ ht inside).elim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc
