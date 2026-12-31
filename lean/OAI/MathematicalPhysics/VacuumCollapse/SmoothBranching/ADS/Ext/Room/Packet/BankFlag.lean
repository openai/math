module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet.BankCairn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankKick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# Funds vocabulary: cash

For the synthetic WKB calls in ADS `rell`, `rattach`.

Here we put together some conditions on the configuration, including
suitability for calling on relay geometries. We do not yet include
checks specific to sharp motion probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Relay Crown Ext.Stage Crown.Stage AxK

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable [Desk] [Calendar]

variable (p : Packet) (k : Case) (i : ℤ)

/-- Nominal width. -/
def stipend (dw : ℝ) : ℝ :=
  if k.lower then Station.tankWidth p.y else dw * s 650

/-- Year at the stand. -/
def yearIndex (p : Packet) (i : ℤ) : Stand → ℤ
  | .now => i
  | .ahead => if p.pair then 1 else i

def bill (a : Stand) : Stagebill :=
  ⟨p.yearIndex i a, p.brochure k a, p.stipend k Calendar.dw⟩

def ensemble : Ensemble :=
  ⟨p.bill k i .now, p.bill k i .ahead, p.pair⟩

/-! ## Symmetries -/

structure Stationary (g : K → Cloth K) : Prop where
  const (v w) : g v = g w
  toric (v x) : ToricAt (g v) x
  rev (v x) : ReversibleAt (g v) x

structure Still (τ : K → K → Prop) : Prop where
  level_time (t x) : p.hall.level (shiftT t x) = p.hall.level x
  level_rot (z x) : p.hall.level (rot z x) = p.hall.level x
  level_rev (x) : p.hall.level (rev x) = p.hall.level x
  steady : Stationary p.wall
  nom_still (h : ¬k.upper) (a) : Stationary (p.brochure k a).nom
  blank (h : ¬k.upper) (a v) : ((p.brochure k a).ledger v).graze = .blank
  pivot_still : ¬k.upper → Stationary (p.pivot k)
  nom_time (h : k.upper) (a u t) (hu : τ u t) (v x) :
    (p.brochure k a).nom (v + u) (shiftT t x) = (p.brochure k a).nom v x
  pivot_time (h : k.upper) (u t) (hu : τ u t) (v x) :
    p.pivot k (v + u) (shiftT t x) = p.pivot k v x
  graze_time (h : k.upper) (a u t) (hu : τ u t) (v T R φ) :
    let G s := ((p.brochure k a).ledger s).graze
    (G (v + u)).x (T + t) R φ = (G v).x T R φ ∧
    (G (v + u)).ζ (T + t) R φ = (G v).ζ T R φ ∧
    (G (v + u)).a (T + t) φ = (G v).a T φ

/-! ## Conditions -/

variable [Aperture] [Silo.Vista] [Bell] [AlmanacTables]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]

structure Cash (p : Packet) (k : Case) (i : ℤ) (pr : Province) (τ : K → K → Prop) : Prop
    extends p.Still k τ where
  valid : (p.roster k).Valid
  bedside : (p.docket k).Bedside
  fit : Crew.Fit p.y.year.crewWidth (p.docket k).pivot
  solo : ¬p.pair → p.next = p.now
  ensemble : (p.ensemble k i).OK pr
  roomy (a r) : k.hasRank r →
    Roomy (k.toll p.y) (p.yearIndex i a) (p.brochure k a).slip
      (p.stipend k Calendar.dw) k.survey.crop r
  loan : 1000 * p.stipend k Calendar.dw ≤ (k.toll p.y).charge
  charge : 10^100 * (Calendar.dw * s 635) ≤ (k.toll p.y).charge
  alpha : UniformZ (Calendar.dw * s 635) (p.docket k).alpha
  wall : UniformZ (Calendar.dw * s 635) (p.docket k).wall
  solvent (x) : Healthy ((p.docket k).patch (p.docket k).pivot x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet
