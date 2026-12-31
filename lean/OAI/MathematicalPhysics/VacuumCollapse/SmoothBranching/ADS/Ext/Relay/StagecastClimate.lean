module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTreaty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWarm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastReprise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.VenueLane

/-!
# Weather with coupons

Stronger options for probe families admitted by the relay.
Cf. `Treaty` (basic licensing) and `Room.Zones.Motion`
(the Boost criterion). In particular, through certain
lane and quiet probe families we can not only license the
packets, but also transport through ruling operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

open Room.Zones
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [Press] [Head]
variable [Grain] [Peaks] [Loom] [Facia] [Keel]

namespace Order
variable [AlmanacTables] [Zoom] [Desk] [Calendar] (o : Order)

/-- Order compatible with this paid lane. -/
structure Lane (j : VenueLane) (z : KV 4 → K) : Prop where
  fee : o.toll.fee = 0
  cap : o.toll.cap = 0
  paid : j.paid o.e.coupon Calendar.slow z
  cost : j.cost o.e.coupon ≤ 1000 * o.toll.charge
  crop (d) : (o.lot d).survey.crop = j.crop
  layers (d) : (o.lot d).All (fun r => 6 ≤ r ∧ j.chooses r)

/-- Initializing year, through at most the wall layer. -/
structure Warm : Prop where
  solo : o.e.pair = false
  warm : warm o.e.y
  layers (d) : (o.lot d).All (· ≤ 8)

abbrev muffler := hush o.e.y.b.hall o.e.y.b.slip

/-- Annular, echo, lane and quiet options. -/
inductive Policy : (K → Passport.Sky × KV 4) → Prop
  | awake {a} : o.Awake a → Policy a
  | echo {v x} : (∀ d, (o.lot d).All (fun r => Coda (o.e.day d).b r v)) →
      Policy (fun u => (v u, x))
  | lane {j z a} : o.Lane j z → a ∈ j.probes o.e.coupon Calendar.slow z →
      Policy (fun u => (Passport.calm (a u).1, (a u).2))
  | hush {a} : o.Warm → a ∈ o.muffler.quiet (Wage.quiet o.e.y.b.slip.year 0) →
      Policy (fun u => (Passport.calm (a u).1, (a u).2))

/-- Probe also testing well on nomination. -/
structure Extra (a : K → Passport.Sky × KV 4) : Prop where
  policy : o.Policy a
  nom (d) : Tabs.Solid Tabs.arc (fun u => Passport.base (o.e.day d).b.nom (a u).1 (a u).2)

/-- All-weather criterion; no test on broad probes. -/
def Covers (P : Tabs.Weather (Fin 3)) : Prop :=
  ∀ q ∈ P \ Passport.broad o.toll, ∃ a, o.Extra a ∧ q = Tabs.ray a

variable [D.Geo.Widget] [T.Disk.Engine]

/-- Boost criterion on ruling transport. -/
def Permits (w : Room.Zones.Weather) : Prop :=
  ∀ d, ∀ a ∈ (o.lot d).outer, ∀ H, 0 ≤ H → H ≤ o.toll.wide → ∀ e,
    Boost w H (fun v => Tabs.ruling (((o.e.day d).b.stave (o.lot d).survey a v).wing e))

structure Warranty (p : Province) : Prop where
  give {P} : o.Covers P → o.Given p P
  lane {j z} : o.Lane j z → o.Permits ⟨fun _ => j.probes o.e.coupon Calendar.slow z⟩
  hush : o.Warm → ∀ q, Wage.quiet o.e.y.b.slip.year 0 ≤ q →
    o.Permits (o.muffler.series q (Wage.step o.e.y.b.slip.year))

end Order

class Climate : Prop where
  warranty [AlmanacTables] [Zoom] [Desk] [Calendar] [D.Geo.Widget] [T.Disk.Engine]
    {p : Province} {o : Order} :
    p.OK → o.OK p → o.Warranty p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
