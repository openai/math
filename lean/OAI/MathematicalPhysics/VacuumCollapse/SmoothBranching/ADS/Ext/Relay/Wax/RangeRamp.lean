module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel.RangeSlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Panel

/-!
# Coupling geometry on the sweep faces

Lane geometry for use in moving rays (`Ramp`). The interaction
with `Zinc` differs according to the walker's role.

* In the soft case (`¬hard`), at an active label its own motion
  box matches the pose rule of the sweep face.
* In the hard case, the wave can move more freely than the pose;
  in compensation, the walk pierces any sufficiently thin margin
  transversely and with secancy control. See `Slide`.

The downwind lane also comes with a stability condition for the
roost, the region where the downwind probes are used.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Room Room.Zones Zinc

variable [Request] [Design] [Forecast] [Block] [Grain] [Loom] [Facia]

section

variable [Zoom]

def hard (i : Seal) (r : Role) : Prop :=
  (i = .upper ∧ (r = .bridge ∨ r = .wall)) ∨
    (i = .lower ∧ r = .wall)

def wants (i : Seal) (r : Role) : Bool :=
  (if i == .roost then Seal.wide else i).chooses r

variable (i : Seal) (c : Coupon) (μ : K) (P : Panel) (a : ℝ)

/-- One lane on a face. On a windy face the second summand
in the probe set uses a separate Seal. -/
def lane : Heel.Lane :=
  let F := c.face μ P
  { toGrid := i.grid c μ
    pocket := if i == .roost then F.pocket a ∩ F.roost else F.pocket a
    exposure := F.exposure
    depth := F.depth
    width := F.retreat }

variable [PiecerAll] [Iron] [Peaks]

def atTime (w : Walk) (t : K) : Pin :=
  (w.v,w.run t)

structure Contact (L : Heel.Lane) (X : Token) : Prop where
  choose (d x) : (Iron.get c X).flag d x → x ∈ L.pocket → i.chooses X.role
  into (d x) : (Iron.get c X).flag d x → x ∈ L.pocket →
    {y | L.nudge x y} ⊆ i.goal c μ X d x
  from_box (d x) : ¬hard i X.role → (Iron.get c X).flag d x → x ∈ L.pocket →
    i.goal c μ X d x ⊆ {y | L.nudge x y}
  back (w) : i = .roost → Zinc.Step c X w → w.swing →
    (∀ t ∈ Set.Icc 0 w.length, (Iron.get c X).flag w.day (atTime w t) ∧
      atTime w t ∈ (c.face μ .wide).pocket 10) →
    atTime w w.length ∈ L.pocket → atTime w 0 ∈ (c.face μ .wide).roost
  pierces (w) : hard i X.role → Zinc.Step c X w → w.swing →
    (∀ t ∈ Set.Icc 0 w.length, (Iron.get c X).flag w.day (atTime w t) ∧ atTime w t ∈ L.pocket) →
    L.thin (atTime w 0) →
      Low 0 (difZ (L.depth ∘ atTime w) 0 1) ∧
        (L.thin (atTime w w.length) → High L.T w.length)

local notation "L" => lane i c μ P a

/-- Contact certificate and width improvement. -/
structure RangePermit : Prop where
  ok : (L).OK
  fine (x) : x ∈ (L).pocket → disc (c.y.slip.x * SmoothBranching.ADS.c 90) x ⊆ {y | (L).nudge x y}
  charge (x) : x ∈ (L).pocket → i.charge c x
  roost (x) : x ∈ (c.face μ P).pocket a ∩ (c.face μ P).roost →
    |ray x.2 3| ≤ 0.01 ∧ c.y.hall.R x.2 ∈ Set.Icc 0.1 0.5
  contact (X : Token) : X.Valid → wants i X.role → Contact i c μ L X

end

variable [Peaks] [PiecerAll] [Iron] [Aperture] [Silo.Vista] [Bell] [Rider]

open Room.CapStage

def floorSet [Zoom] (c : Coupon) : Chamber :=
  lower c.y.hall.s (K.real Grain.p) (c.y.twin 0 7.2)

/-- Coupling to the sweep geometry. The same ledgers
underlie the palette and this extra contact certificate. -/
class Ramp : Prop where
  face [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → ∀ (i : Seal), i.earned g.coupon Calendar.slow →
      ∀ P, i.panel = some P → ∀ a ∈ levels, RangePermit i g.coupon Calendar.slow P a
  floor [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p → Seal.floor.earned g.coupon Calendar.slow →
    ∀ x : Pin, x.2 ∈ (floorSet g.coupon).region → Seal.floor.charge g.coupon x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax
