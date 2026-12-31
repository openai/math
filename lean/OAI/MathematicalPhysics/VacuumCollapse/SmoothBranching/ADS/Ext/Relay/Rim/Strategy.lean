module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Office

/-!
# Cap strategy

For the sleeve tests of `Facet.Zinc`. We signal solidity by
horizontal coverage (launch-depth clearance; we'll additionally
have endpoint-depth clearance in uses of this). In particular the
lower cutoff is *not* meant to require any corner tests; points
low in launch depth will instead be solid for another seat. Thus
the only reply depth we need is that of the upper shoulder.

Tests can then follow essentially the ruling velocity, including
near the low-depth end and for movements used to check matching
in a mask. At exposed encounters of different slots, strict
corners will follow from secants of our approximately parabolic
trajectories.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open DSL ZoomCalc Zinc Silo

section
variable [Zoom]

namespace Piece

variable (f : Piece K)

/-- Upper-shoulder depth. -/
def depth (x : K4) := f.h - f.spool x

/-- Clearance in depth and launch depth, for accessing the slot. -/
structure Flag (x : K4) : Prop where
  halo : f.halo x = 1
  low : 0.0003 ≤ f.spool x
  upper : 42 * f.gap ≤ f.depth x
  tide : 0.37 ≤ f.ratio x

/-- Interior in launch depth. The parameter sets the shoulder
clearance. Used as the solidity criterion. -/
structure Interior (δ : K) (x : K4) : Prop where
  halo : f.halo x = 1
  low : 0.004 ≤ f.spool x
  upper : δ ≤ f.depth x

/-- Walk permission. March along the ruling in outward
orientation (a small wrong-way start allowed), within elementary
time and launch-depth limits. For swings we ask for clearance as well. -/
def Foot (w : Walk) : Prop :=
  ∃ (l : Launch K) (t d : K),
    |d| = 1 ∧ 0.0003 ≤ f.M l ∧ 38 * f.gap ≤ f.h - f.M l ∧
    (∀ u, w.run u = f.pos (l,t+d*u)) ∧
    ∀ u ∈ w.span, d * ((t+d*u)/f.m.L) ∈ Set.Icc (-0.001) 2 ∧
      (w.swing → f.Flag (w.run u))

end Piece

variable [Request] [Design] [Block]
variable (h : Hall K) (i : Seat)

/-- Outbound velocity criteria in pocket coordinates. -/
structure Going (z : K) (u : K4) : Prop where
  rate : |u 3| ∈ Set.Icc (h.d ^ s 605) 2
  size : Cart.size u ≤ 3 * |u 3|
  slope : |u 2| ≤ 2 * (stone h).L * |u 3|
  outer : -0.02 * |u 3| ≤ z * u 3
  heading : u 2 / (stone h).L + z * u 3 ≤ 0.02 * |u 3|

/-- Pushed to spacetime. -/
def Outbound (x τ : K4) : Prop :=
  ∀ ⦃a⦄, Patch h x a → ∃ u, vector h a u = τ ∧ Going h ((stone h).z pen a - i.band.bar) u

/-- Use this strategy with the family of full-crop pieces
for one seat. -/
def strategy (F : Bool → K → Piece K) : Plan where
  solid q := (F false q.x.1).Interior (h.d ^ s 640) q.x.2
  flag d x := (F d x.1).Flag x.2
  reply q := {
    D := fun d x => (F d x.1).depth x.2
    E := fun d _ => (F d 0).gap
    test := {τ | Outbound h i q.x.2 τ}
    tag := none }
  onFoot w := (F w.day w.v).Foot w

end

variable [Request] [Design] [Forecast] [Block]

def plan [Zoom] (c : Coupon) (i : Seat) : Plan :=
  strategy c.y.hall i (fun d v =>
    (annual (c.day d).print).piece i .full ((c.day d).nom v))

@[instance_reducible] def plans : RimIron :=
  ⟨fun c n => plan c (Seat.ofSlot n)⟩

/-- The strategy fits the assembled iron. -/
class Policy [Iron] : Prop where
  use [Zoom] (c i) : Iron.get c ⟨.rim, Seat.slot i⟩ = plan c i

section
variable [FlyIron] [ArcIron] [BridgeIron] [MateIron] [WallIron] [PoleIron]

attribute [local instance] plans

theorem policy [Iron] [IronCast] : Policy where
  use _ _ := (IronCast.rim ..).trans (congrArg (plan _) (Seat.ofSlot_slot _))

end

/-! ## Using the strategy -/

def Seat.token (i : Seat) : Token := ⟨.rim,i.slot⟩

namespace Ground
variable [Zoom]

def pad (p : Ground) (c : Coupon) (i : Seat) (d : Bool) : K → Piece K :=
  p.piece (c.day d) i .full

variable [PiecerAll]

/-- In a coupon we see the prescribed values and strategies. -/
structure Posted [Iron] (p : Ground) (c : Coupon) : Prop where
  venue : c.y.hall = p.hall
  sleeve i d v : sleeve c i.token d v = (p.pad c i d v).sleeve
  rule i : Iron.get c i.token = strategy p.hall i (p.pad c i)

end Ground

section
variable [Show] [Cast] [PiecerAll] [Fit]

theorem Seat.valid (i : Seat) : i.token.Valid := by
  change i.slot ∈ (Piecer.piece .rim).slots
  rw [cast_piece]
  exact i.slot_mem

theorem exists_seat {X : Token} (hx : X.role = .rim) (h : X.Valid) :
    ∃ i : Seat, X = i.token := by
  rcases X with ⟨r,n⟩
  change r = _ at hx
  subst r
  change n ∈ (Piecer.piece .rim).slots at h
  rw [cast_piece] at h
  exact ⟨.ofSlot n, by rw [Seat.token, Seat.slot_ofSlot h]⟩

namespace Ground

variable [Zoom] [Iron]

theorem posted [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] [Policy]
    {p : Ground} {c : Coupon}
    (h : ∀ d, ∃ j w, Event p.toProvince j (c.day d) w) :
    p.Posted c := by
  have hy : c.y.hall = p.hall :=
    let ⟨_,_,e⟩ := h false
    e.hall
  have piece (i d v) :
      (Rim.annual (c.day d).print).piece i .full ((c.day d).nom v) = p.pad c i d v := by
    obtain ⟨_,_,e⟩ := h d
    rw [annual_ground e]
    rfl
  refine ⟨hy, fun i d v => ?_, fun i => ?_⟩
  · change (Piecer.piece .rim).sleeveK _ _ i.slot = _
    rw [cast_piece]
    dsimp only [recipe]
    rw [Seat.ofSlot_slot]
    exact congrArg Piece.sleeve (piece ..)
  · rw [Seat.token, Policy.use, plan, hy, show (fun d v =>
      (Rim.annual (c.day d).print).piece i .full ((c.day d).nom v)) = p.pad c i from
      funext fun d => funext (piece i d)]

end Ground

end

namespace Ground.Posted

variable [Zoom] [PiecerAll] [Iron]
variable {p : Ground} {c} (h : p.Posted c) (i : Seat)
include h

theorem value (d w x) : value c i.token d w x = (p.pad c i d x.1).value x.2 := by
  rw [Zinc.value,h.sleeve]; rfl

theorem solid (q) : (Iron.get c i.token).solid q ↔
    (p.pad c i false q.x.1).Interior (p.park.ε 640) q.x.2 := by
  rw [h.rule]; rfl

theorem flag (d x) : (Iron.get c i.token).flag d x ↔ (p.pad c i d x.1).Flag x.2 := by
  rw [h.rule]; rfl

theorem foot (w) : (Iron.get c i.token).onFoot w ↔ (p.pad c i w.day w.v).Foot w := by
  rw [h.rule]; rfl

theorem D (q d x) : (reply c i.token q).D d x = (p.pad c i d x.1).depth x.2 := by
  rw [reply,h.rule]; rfl

theorem E (q d x) : (reply c i.token q).E d x = (c.day d).slip.dial.Δ := by
  rw [reply,h.rule]; rfl

theorem tag (q) : (reply c i.token q).tag = none := by
  rw [reply,h.rule]; rfl

theorem test (q τ) : τ ∈ (reply c i.token q).test ↔ Outbound p.hall i q.x.2 τ := by
  rw [reply,h.rule]; rfl

end Ground.Posted
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Rim.plans
  SmoothBranching.ADS.Ext.Relay.Rim.policy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
