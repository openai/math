module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Footage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.TraceThroughApertureSlots
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.Office


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open KernelSynthesis LocalProgram PressureLaw Sharp Cadence
open BufferedCylinder (Day Hall)
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Charts for the short-path planning problem, on the port stations. -/
class Canvas where
  chart : Port → Chart

open Canvas

variable [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]

/-- Port station (`Sharp.island i`). -/
abbrev station (i : Port) := FinalInsertion.Station.port i
abbrev scene (i : Port) := arena (station i)

/-- The patch used for planning is on one port island,
the axes are the tilted flag, the motion is short-path. -/
class Framed [Canvas] [FinalInsertion.Collars] : Prop where
  region (i) : (chart i).U = (station i).U
  collar (i) : (chart i).collar = (station i).collar
  launch (i) : (chart i).launch = (scene i).c.a'
  axes (i) : ∀ x ∈ (chart i).U, ∀ t ∈ (chart i).tape,
    (chart i).axes (t, x) = (GramTriple.mount (station i).e α).push ((scene i).N x t)
  strain (i) : ∀ x ∈ (chart i).U, ∀ t ∈ (chart i).tape,
    (chart i).A (t, x) = MovingDomain.strainY Screen.short (t, x)

variable [Switch]

/-- Sources with prescribed focus times. -/
class Album where
  focus : Port → Switch.ι → 𝓡
  source : Port → Source Switch.ι Switch.σ

open Album

class Filed [Canvas] [Album] : Prop where
  patch (i) : (chart i).Patch
  timing (i) : Timing (focus i)
  source (i) : (source i).OK (chart i) (focus i)

variable [Kit]

/-- Common appointment index type. -/
abbrev Appt := KernelSynthesis.Date Switch.ι

/-- Common branch index type. -/
abbrev CueNo := KernelSynthesis.Branch Switch.ι

class Releases where
  /-- Slope targets for binning. -/
  slopes : Port → Switch.ι → AsymptoticVector3 → 𝓡
  /-- Lens appointments. -/
  grid : Port → Grid Appt
  /-- Tickets for lensing geometry and kick strengths. -/
  panels : Port → Appt → Sharp.Lens
  /-- Scripts and coefficients on branches. -/
  book : Port → Book CueNo Appt Switch.σ

open Releases

/-- Lens data used in preparing a wide aperture. -/
def raw (l : Sharp.Lens) (x : AsymptoticVector3) := ((l.power x, l.kick x), l.focus x)

variable [Canvas] [Releases]

/-- Appointment wire settings. -/
def settings (i : Port) (k : Appt) (x : AsymptoticVector3) : Wire :=
  ⟨(chart i).launch, (grid i).b k x, (panels i k).power x, ((panels i k).kick x).dose⟩

variable [Terminal]

def Releases.oracle (i : Port) : Oracle Appt := fun k x h g v =>
  Terminal.hear ((panels i k).focus x) (t1.gate nodeB) finish
    ((settings i k x).state g) h ((settings i k x).test ((chart i).tip h) g v)

/-- Guarantees on releases, culminating in the conditional realization
result at `programs`. -/
class Planned [Album] : Prop where
  issued (i) : (grid i).Issued (chart i) (focus i) (slopes i)
  ticket (i j) : (panels i j).Ticket (scene i)
  slope (i j) : ∀ x ∈ (chart i).U,
    ((panels i j).kick x).slope = tangentSlope α ((grid i).b j x)
  time (i j) : ∀ x ∈ (chart i).U, ((panels i j).focus x).time = (grid i).focus j
  ni (i) : NearlyInternalOn (fun p => raw (panels i (Index.decode p.1)) p.2)
    ((Index.count Appt).idx ×ˢ (chart i).U)
  wide (i j) : ∀ x ∈ (chart i).U, ∀ v ∈ steps 0.04 800.8,
    Disc (fun z => raw (panels i j) (x + z • v))
  ok (i) : (book i).OK (chart i) (grid i)
  programs (i) : (book i).Programs (chart i) (oracle i) (source i)

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
