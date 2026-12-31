module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.PrescribingKWaveAmplitudes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadoutAndReference
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Statement


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

/-!
## Inputs to rectification

Boundary graph, flux, and K pressure with estimates and leading terms
already identified. This isolates the calculation from the
particular solver supplying the data.
-/

section

variable [Capacity]

/-- Data for rectification: partner prescription, K pressure packet,
graph of inner edge, graph flux primitive. -/
structure Graph where
  b : Partner trios
  p : Skt
  surface : Skt
  f : Skt

variable [Backdrop]

/-- Outcomes needed for the analysis of K-wave beats. -/
structure Primaries (w : Width) (b : Partner trios) (p : Skt) : Prop where
  box : b ∈ trios.partnerBox w
  «matches» : ResonanceTuning.Matches (preset b) p
  good : Good w p
  asleep : ∀ i, ∀ x ∈ slab.dom, Time.alpha x.1 = 0 → p (trios.primary i) x = 0

namespace Graph

variable [Vacuum] (r : Graph)

/-- Graph displacement. -/
def y : Skt := r.surface - ExteriorPotential.half

/-- Converted flux in the bore. -/
def g : Skt := ExteriorPotential.cvt .inner r.surface r.f

/-- Added velocity on the graph. -/
def v (d : ExteriorPotential.Dir) : Skt := ExteriorPotential.vel .inner r.surface r.f d

/-- Axial velocity on flat wall using unconverted flux. -/
def vx : Skt := ExteriorPotential.flatVel .inner r.f .z

/-- Angular velocity on flat wall using unconverted flux. -/
def va : Skt := ExteriorPotential.flatVel .inner r.f .a

abbrev coarse : ℝ := Real.exp (-0.41)
abbrev kError : ℝ := ‖A‖ * Real.exp (-0.1)

/-- Bounds and leading terms needed on graph and primary waves. -/
structure Tested (w : Width) : Prop where
  primary : Primaries w r.b r.p
  valid : ExteriorPotential.Valid r.surface
  good_y : Good w r.y
  good_f : Good w r.f
  norm_y : ‖r.y‖ ≤ coarse
  norm_f : ‖r.f‖ ≤ coarse
  y_low (l : Label) : l.low → ‖r.y l‖ ≤ Real.exp (-0.56)
  f_low (l : Label) : l.low → ‖r.f l‖ ≤ Real.exp (-0.56)
  high (l : Label) : ¬l.low →
    ‖(red r.f - dt r.y) l‖ ≤ Real.exp (-1)
  yD (l : Label) : l.isD → ‖(r.y - height) l‖ ≤ ‖A‖ * Real.exp (-0.145)
  yK (l : Label) : l.isK →
    ‖(|fixed (Label.a l)| * K) • r.y l - r.p l‖ ≤ kError
  vxK (l : Label) : l.isK → ‖r.vx l - r.p l‖ ≤ kError
  vaK (l : Label) : l.isK → ‖r.va l‖ ≤ kError

end Graph

end

/-! ## Bounds on low graph flux -/

/-- Quiet through the axis control region. -/
def Quiet (f : Skt) : Prop :=
  ∀ (l : Label), l.low → ∀ x ∈ slab.dom, ‖x.2‖ ≤ 1 → ‖f l x‖ ≤ Real.exp (-1.001)

/-- Stronger, for through the wake. -/
structure Still (f : Skt) : Prop where
  near (l : Label) : l.low → ∀ x ∈ slab.dom, ‖x.2‖ ≤ Real.exp 0.2 →
    ‖f l x‖ ≤ Real.exp (-1.1)
  far (l : Label) : l.low → ∀ x ∈ slab.dom,
    ‖f l x‖ ≤ Real.exp (-1.1) / zRate .narrow x.2

/-! ## Rectification law -/

section

variable [Capacity] [Meters] [Shade]

/-- Jet response, after accounting for incident velocity and removing
the bias. We will retarget against its real part. -/
def response (f : Skt) : Cap.Goal :=
  fun l => readProbe l f + (if l.i = 2 ∧ l.k = 0 then U • 1 else 0) - Shade.bias l

variable [Backdrop] [Vacuum] [Plate]

/-- Main rectification step (`Flux`). On tested graphs:
* Response error bound if quiet centrally.
* Spectrum (under smallness of the partners) and axial/angular
  velocity tracks, in narrow class with stillness through the wake. -/
class TransferLaw : Prop where
  slow {r : Graph} {w} : r.Tested w → ∀ l, Cap.Slow w (response r.g l)
  size {r : Graph} {w} : r.Tested w → ‖response r.g‖ ≤ 1
  response_err {r : Graph} {w} : r.Tested w → Quiet r.f →
    ∀ l, ∀ t ∈ timeTile.dom, -emissionTimescale ≤ t →
      ‖emissionTimescale * cre (response r.g l t) - trios.cross l
        (fun i => r.b i t)‖ ≤ Real.exp (-0.7 * Ex.g)
  spectrum {r : Graph} {q} : r.Tested .narrow → Still r.f → PartnerSmall r.b q → Spectral q r.g
  axial {r : Graph} : r.Tested .narrow → Still r.f →
    Tracks Plate.low Plate.high (r.v .z)
  angular {r : Graph} : r.Tested .narrow → Still r.f →
    Tracks 0 0 (r.v .a)

end

/-! ## Low flux through the core -/

open ElasticDrive

/-- The wake allows an axial tail, and for wide packets we do not attempt
integration across large distances from the incoming end using the
kinematic condition. If we have a narrow comparison solution with same
feed and plate, **difference** of the kinematic conditions suffices
through the core: agree upstream of the core and can tolerate larger
time frequencies while integrating through the short interaction region. -/
class ThroughLaw [ElasticDrive.Elastic] [DirectMap] : Prop where
  quiet {w} {s s' : State} : s.Core true w → s'.Core true .narrow →
    s.feed = s'.feed → s.gr.part Label.isD = s'.gr.part Label.isD → Quiet s.iF

/-! ## Outputs -/

/-- Jet targeting solver produces tuned data. -/
class TunedLaw [Capacity] [Plate] [Vacuum] [DirectMap]
    [ResonanceTuning.Certificate] [Rectification.Solver] : Prop where
  tuned {w x} : x ∈ box w → ResonanceTuning.Tuned w (aim x)

/-- Pressure amplitudes of targeted packets; used at the reference. -/
class PortraitLaw [Capacity] [Backdrop] [Rectification.Solver] : Prop where
  recover {w x} : x ∈ box w → ∃ b ∈ trios.partnerBox w,
    PartnerSmall b x.2 ∧ ResonanceTuning.Matches (preset b) (aim x).Pk

/-- Spectrum on the reference solution. -/
class GuardLaw [Capacity] [Backdrop] [Demand] [Reference] [Vacuum] : Prop where
  spectrum : Spectral Demand.target (ExteriorPotential.cvt .inner origin.iY origin.iF)

/-- Plate signal tracks velocity on bore graph. For the slow edge solver. -/
class TraceLaw [Vacuum] [Plate] [Reference] : Prop where
  pilot : Pilot Plate.drift Plate.low Plate.high
  axial : Tracks Plate.low Plate.high (ExteriorPotential.vel .inner origin.iY origin.iF .z)
  angular : Tracks 0 0 (ExteriorPotential.vel .inner origin.iY origin.iF .a)

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
