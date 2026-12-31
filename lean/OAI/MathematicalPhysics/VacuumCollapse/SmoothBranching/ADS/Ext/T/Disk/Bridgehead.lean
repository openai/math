module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPrint

/-!
# Disk part of an activation

Actuator geometry in the private disks (layers after the three annular
layers). These layers have a common open-region score extending all the
way to the innermost positive depths. In fact only layer three will have
actors. We can let them propagate again and again, protecting this
layer's open region *and* that of every annular layer.

Here we specify the disk part of the activation geometry and of the launch
split result. The latter handles the nuances of coverage on the private
disk, down to the scale of the core ring; cf. ADS `tprivate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Silo.Passport Rotate DSL

open D.Geo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
  [Glide.Early] [AlmanacTables] [Script] [Engine]

section
variable [D.Geo.Widget] [Relay.Press] [Relay.Head] [Relay.Loom] [Pen.Press]
  [Zoom] [Desk] [Desk.Compact] [Scenario]

/-- Footprint control for short chords. -/
abbrev Waves (b : Brochure) :=
  Foam b.hall.ann b.slip.dial (Widget.flagsK b.print.hall b.print.year).sound

structure Port (y z : Brochure) : Prop where
  now : y.toTicket = nowTicket
  next : z.toTicket = nextTicket
  here : Quay y (.base y.slip.year)
  there : Quay z (.base y.slip.year)
  jump {v v' t θ} : (lattice y).Jump v v' t θ →
    NomMatch (Iso.az t θ) Set.univ (y.nom v) (y.nom v')
  waves : Waves y
  ahead : Waves z

/-- Preservation of core and envelope thresholds. -/
def Keeps (y : Brochure) (X X' : K4) : Prop :=
  ∀ j, ∀ h ∈ Set.Icc (-10 : ℝ) 10, ∀ v,
    (X ∈ Act.patch (y.through j) h v → X' ∈ Act.patch (y.through j) h v) ∧
    (X ∈ Act.patch (y.envelope j) h v → X' ∈ Act.patch (y.envelope j) h v)

structure Gift (s : Act.Scene) (a : Year.Cell) (D : K → Set K4) : Prop where
  display : (s.now a).Display D
  clean : (s.now a).Clean (s.test a.rank)
  focused : (s.now a).Focused s.nom
  clear {v x} : Act.Query s.toGeography a.rank v x →
    (s.now a).ClearAt v (Plate.shell (s.energy v) x)

structure Season (y z : Brochure) (p : Year.Rank → Incidence.Plan) : Prop where
  motion {s w X X'} : Coast y.hall s w → 0 < s.dial.Hdiam → Swoop w X X' → Keeps y X X'
  now {a} : a ∈ outer (all y .full) →
    Gift (troupe y z p) a (fun _ => exhibit y)
  next {a} : a ∈ outer (all z .lite) →
    ((troupe y z p).next a).Clean ((troupe y z p).testAhead a.rank)
  coverage (j : Year.Rank) : 3 ≤ j.val → ∀ h H r P θ φ : ℝ,
    0.07 < h → h < H → H < 0.95 → 0.06 < r → r < P → P < h →
    0.03 < θ → θ < φ → φ < 0.95 →
    ((troupe y z p).door j h H r P θ φ).Coverage

end

class Bridgehead : Prop where
  season [D.Geo.Widget] [Relay.Press] [Relay.Head] [Relay.Loom] [Pen.Press]
    [Zoom] [Desk] [Desk.Compact] [Scenario] {y z} : Port y z → ∀ p, Season y z p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
