module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Inherit
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pilot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Protocol
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScoreStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.SheetCirculation

/-!
# Reading across the quiet seam

The full long-flight reel must follow the charging reel. Rather than
putting these reels next to one another in calculations (they arise
from different packet algebras), we compare the quiet reel to the launch
scroll *at evaluation*. This also remembers how the air inherited at
launch reads the quiet vacuum, even slightly beyond the matching region.

We also record properties of the launched density/free profile for
the two-way solver.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField ChamberSolution ThroughLayer FiberEquations Set Slot

variable [Scale] [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Floe] [EmissionCurve]

abbrev departure := CylinderEvolution.win.tile.dom ∩ Iio CylinderEvolution.covered

structure TheyMeet (p : Pic) (f : Scroll CylinderEvolution.stage) : Prop where
  cell (b i) {s} : s ∈ sites departure →
    Patch.IceRel (dj s.x) (shift s.x) (p.cell b i (s.old ξ)) (f.cell b i s)
  blank : ∀ t ∈ departure, ∀ x, p.inc (slot t) x = 0
  air (i) {n} : n ∈ nodes departure → ∀ h ∈ Column.heightTile.dom,
    let e := convert (p.branch i (slot n.t) (coord (n.atHeight h)))
    f.readAir i n h = (Air.cyl n.a e.1 e.2).via (algebraMap 𝓡 𝓒)

variable [Capacity] [Prelude] [Tune] [Harp] [CylinderEvolution.Route]

/-- Which launch scrolls follow which preludes. -/
class Law : Prop where
  meet {p : Prompt} : p.OK → ∀ σ ∈ loose,
    TheyMeet (Prelude.reel p σ) (CylinderEvolution.enter (Harp.note (p.request σ)))

end HarmonicTransfer.Seam

namespace HarmonicTransfer.CylinderEvolution

/-! ### Boarding for the long flight

Interface for the quiet launch and the common ordinary density
(profile without floors). In the laboratory phase convention its
argument is reduced modulo meridian length.
-/

open Analysis.AsymptoticField ThroughLayer
open scoped FastPack CylinderEvolution.FastFlight

variable [Scale] [Params] [FarApart] [Capacity]
variable [Route] [Layout]

class Route.Weight [Skyline] [ChargingGeometry.Selected] [SkylineLaw] : Prop where
  weight_eq {n : Note} (hn : n ∈ noteSet) :
    (launch n).weight = stringVol win.slab n.stress

class Route.Formula [LayoutBounds] [EmissionCurve]
    [EmissionCurve.Props] [KPop] [DPop] [PadPop] [GratingSpectrum] :
    Prop where
  free_eq {n : Note} (hn : n ∈ noteSet) (b i l) {x} (hx : x ∈ win.slab.qSlab.dom) :
    (launch n).free b i l x =
      SeedWidth.data n.gr b i x.1.2 x.2 (chart.bar ((Itin.lab b i).A x)) l

export Route.Weight (weight_eq)
export Route.Formula (free_eq)

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
