module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Alignment
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.AligningKHSlotsToTraces
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Masks
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes

/-!
# Reporter placement contracts

Branch assignment over ports, label mask layout, angle aperture window.
We collect these interfaces here: they support separate constructions
of branch commissions, of marker and label weaves, and of the angular
placements; also of the would-be playback on each branch.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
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

/-!
## Branch prescription in theater coordinates

Full shots given the branch script and the lens-kick pair. Independent
of marking, angle aperture placement and tilt masks.
-/

section
variable [Scale]

variable [Params]

/-- Tilt of a triple in station coordinates. -/
def tilt (t : Triple) : 𝓡 := α + (inclination t.tilt).x.2

/-- Slope of the weak brush shot. -/
def brushSlope (t : Triple) : 𝓡 := tangentSlope (tilt t) t.b

/-- Triple shear field in its own flag. -/
def Aimed (e : AsymptoticVector2) (q : Sharp.Shot) (s : PlaneKinematics.Shear) :=
  let k := mk3 e q.slope
  let g := -q.dose • asymptoticUnitVec 2
  let R := (GramTriple.mount e α).rotate s.flag
  s.flag.det = 1 ∧ Stroke.Axis R k g ∧ Stroke.amp R k g = s.amp

variable [Switch] [Kit] [Releases]

open Releases

/-- License data for this script (plateau strength for strong shots). -/
def stamp (i : Port) (j : CueNo) : Stamp :=
  let r := (book i).script j
  ⟨tilt ∘ r, fun k => (r k).L, brushSlope ∘ r, panels i ((book i).date j)⟩

/-- Brush doses to use together with the stamp. -/
def brushIn (i : Port) (j : CueNo) (k : Fin 4) : 𝓡 := ((book i).script j k).kick

/-- Shots including brush plateau. -/
def shots (i : Port) (j : CueNo) (x : AsymptoticVector3) : Fin 14 → Sharp.Shot :=
  (stamp i j).full (brushIn i j) x ∘ Part.ofIndex

/-- Full shots. Final dose is irrelevant; use zero. -/
def run (i : Port) (j : CueNo) (x : AsymptoticVector3) : Address := (shots i j x, 0)

lemma shots_full (i j x) (r : Part) :
    shots i j x r.index = (stamp i j).full (brushIn i j) x r := by
  rw [shots, Function.comp_apply, Part.ofIndex_index]

lemma run_plate (i j x) : (stamp i j).Plate 14 x (run i j x) := by
  constructor
  · intro p _
    simp only [run, shots_full]
    cases p <;> rfl
  · intro p _ hp
    simp only [run, shots_full]
    cases p <;> first | rfl | contradiction

/-- Branch focus parameters. -/
abbrev aim (i : Port) (j : CueNo) := (stamp i j).lens.focus

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]

open Canvas

/-- Script axis identification and shooting bounds. -/
class Commissioned : Prop where
  good (i j) : (stamp i j).Good (scene i)
  ordinary (i j) : ∀ x ∈ (station i).U, Address.Ordinary (run i j x)
  axes (i j x) (h : Fin 12) :
    Aimed (station i).e (shots i j x (h.castLE (by decide))) (((book i).script j).word h)
  store (i) : Store (station i).U (shots i)
  wide (i j) : ∀ x ∈ (station i).U, ∀ v ∈ steps 0.04 800.8,
    Disc (fun z => shots i j (x + z • v))
end

/-!
## Through a hypothetical branch to the last slot

We can follow an assigned branch without placing its apertures.
Use the full shots; in particular the shooting focus from the
stamp. We trace on V (long path); need strong spatial prices on
the final suffix via its short counterpart.
-/

section
variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]
variable [Switch] [Kit] [Releases]

/-- Energy's input shape and clock before the last slot. -/
abbrev tip (i : Port) (j : CueNo) (x : AsymptoticVector3) : 𝓡 → State :=
  shapeAt i x (run i j x)

/-- Frame then. -/
abbrev terminalF (i : Port) (j : CueNo) (x : AsymptoticVector3) (t : 𝓡) : AsymptoticMatrix3 :=
  (traceAt i x (run i j x) 14 t).1

/-- Terminal energy axes. -/
def tipTri (i : Port) (j : CueNo) (x : AsymptoticVector3) (t : 𝓡) : GramTriple :=
  (GramTriple.mount (station i).e α₂).push (terminalF i j x t)

abbrev hall (i : Port) : Set Event := stage ×ˢ U i
abbrev playing := Icc onset finish
abbrev afterAt := t1.gate nodeB
abbrev hearing := Icc afterAt finish

/-- Line directions for suffix prices. -/
abbrev roads := steps 0.991 801.8
end

/-!
## Vertical marker pulses

These functions are shared by all the port stations and record
how the pressure-writing branches of a station are interleaved.
Marker itself has mean one in the sense of the primitive bound.
The guard patches are strictly disjoint.
-/

section
variable [Scale]

variable [Params] [Switch] [Kit]

/-- Pattern of vertical stripes, common to all the stations. -/
class Stripe where
  mark : CueNo → 𝓡 → 𝓡
  guard : CueNo → 𝓡 → 𝓡

/-- Width for the marker masks. -/
def warp : Set 𝓡 := {v | ‖v‖ ≤ (cap 807)⁻¹}

variable [Stripe]
open Stripe

/-- Markers (pulses) and guards on slightly wider stripes. -/
class Striped : Prop where
  size : ‖Index.size CueNo‖ ≤ cap 802
  mark : Bill (Box.jet univ warp) mark (cap 802)
  guard : Bill (Box.jet univ warp) guard 1
  primitive (j) : ∃ f : 𝓡 → 𝓡, Regular f ∧
    (∀ z, ‖f z‖ ≤ (cap 803.8)⁻¹) ∧ ∀ z, dirDerivWithin univ 1 f z = Stripe.mark j z - 1
  range (j z) : Stripe.guard j z ∈ Icc 0 1
  full (j z) : Stripe.mark j z ≠ 0 → Stripe.guard j z = 1
  apart {j k z} : Stripe.guard j z ≠ 0 → Stripe.guard k z ≠ 0 → j = k
end

/-!
## Label fields delivered ahead of aperture scheduling

Weaving between the warp stripes and the script entries:
the strength fields are issued on a dedicated slow aperture
(`beam`); brushes additionally need a per-triple mask.
Where we will ask to transmit a signal or coefficient,
all these permissions are full.

These fields are on the labels only; they don't yet select
actual KH angles, which depend on aperture histories.
Paper III §§RL–RM.
-/

section
variable [Scale]

/-- Label fields, slow except for the brush masks `soft`. -/
class Weave where
  beam : AsymptoticVector3 → 𝓡
  soft : Fin 4 → AsymptoticVector3 → 𝓡
  dose : Fin 14 → AsymptoticVector3 → 𝓡
  peak : AsymptoticVector3 → 𝓡
  axis : AsymptoticVector3 → 𝓡
  lens : AsymptoticVector3 → 𝓡

variable [Params]

/-- Width for the slow label masks and doses. -/
abbrev loomWidth := KernelSynthesis.steps 0.04 807

/-- Width for brush masks and pressure-writing coefficients. -/
abbrev threadWidth := KernelSynthesis.steps 0.977 807

/-- On the whole label space. -/
abbrev slowBox := Box.jet univ loomWidth
abbrev thinBox := Box.jet univ threadWidth

variable [Weave]
open Weave

/-- Price of the focus peak. -/
abbrev tall := ‖B‖ ^ 2 * cap 728

/-- Through the stated widths and prices. -/
class Measured : Prop where
  beam_range (x) : beam x ∈ Icc 0 1
  soft_range (j x) : soft j x ∈ Icc 0 1
  brush (j x) : ‖dose (Part.brush j).index x‖ ≤ (cap 800.99)⁻¹
  beam : Tab slowBox beam 1
  soft (j) : Tab thinBox (soft j) 1
  dose (k) : Tab slowBox (dose k) (spn 1.062)
  peak : Tab slowBox peak tall
  axis : Tab slowBox axis (spn 1.062)
  lens : Tab slowBox lens (spn 1.062)

variable [FinalInsertion.Marker]

/-- Issued focus value. -/
def target (x : AsymptoticVector3) :
    Focus := ((FinalInsertion.Marker.focus (x 2), peak x), axis x, lens x)

/-- Issued vertical slope. -/
def slant (k : Fin 14) (x : AsymptoticVector3) : 𝓡 :=
  FinalInsertion.Marker.tilt (slot k.castSucc) (x 2)

/-- Neighborhood in which an issuance license extends. -/
abbrev Nearby (x y : AsymptoticVector3) : Prop :=
  ‖hor (y - x)‖ ≤ kp (-0.979) ∧ ‖(y - x) 2‖ ≤ (cap 810.1)⁻¹

variable [BufferedCylinder.Day] [Act] [Material.Farm] [LaunchLabels.Address]

/-- The beam authorizes lighting; its appreciable values authorize
nearby geometry too. -/
class Territorial : Prop where
  occupancy (x) : beam x ≠ 0 → x ∈ yard 7.2 ∩ FinalInsertion.litPort 0.9
  focus (x) : 0.01 ≤ beam x → ∀ y, Nearby x y → (target y).OK

/-- Issuance as a script address (final placeholder zero). -/
def issuance (x : AsymptoticVector3) : Address := (fun k => (slant k x, dose k x), 0)

section
variable [BufferedCylinder.Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]

/-- Label-level geometry, through an issuance neighborhood. -/
class Threaded : Prop where
  marked (i) : ∀ x ∈ (station i).U, 0.01 ≤ beam x →
    ∃ s : Stamp, s.Good (scene i) ∧ target x = s.lens.focus x ∧
      (∀ j, soft j x ≠ 0 → s.Open (scene i) j x) ∧
      ∀ y, Nearby x y → s.Plate 14 y (issuance y) ∧ ∀ k, slant k y = slant k x
end

variable [Switch]

/-- Global label coefficients. Payments include the stripe height. -/
class Freight where
  fee : AsymptoticVector3 → 𝓡
  pin : Switch.σ → AsymptoticVector3 → 𝓡

variable [Freight]
open Freight

/-- Through-beam region with full permissions. -/
def Bright (x : AsymptoticVector3) : Prop :=
  beam x = 1 ∧ ∀ j, soft j x = 1

/-- Fees and pins at narrow widths. -/
class Charged : Prop where
  permission (x) : fee x ≠ 0 ∨ (∃ k, pin k x ≠ 0) → Bright x
  fee : Tab thinBox fee (cap 802.1)
  pin : Bill thinBox pin (cap 802.1)

variable [Kit] [Releases] [Stripe]
open Releases Stripe

/-- The labels carrying branch payments. -/
def Cue (i : Port) (j : CueNo) (x : AsymptoticVector3) : Prop :=
  x ∈ (station i).U ∧ mark j (x 2) ≠ 0 ∧ (book i).Used j x

/-- Emitting exactly where needed, with a license there. -/
class Loaded : Prop where
  cue {i j x} : Cue i j x →
    Bright x ∧ (issuance x).1 = shots i j x ∧ target x = (stamp i j).lens.focus x ∧
      fee x = mark j (x 2) * (book i).coeff j x ∧
      ∀ k, pin k x = mark j (x 2) * (book i).pin j k x
  idle {x} : (¬ ∃ i j, Cue i j x) → fee x = 0 ∧ ∀ k, pin k x = 0
end

/-!
## Static placement data on each lot

Of the 14 pre-final shots in a branch, all but lens and kick have
constant strengths across the lot. The slope of the kick (weak slot after the lens)
can vary to secure a ticket across that domain (needed to price
the pressure kernels). But we have an advertised
*constant* kick slope with agreement wherever the bin mask permits.
Use the constant slope for vertical tilt posting.

Collect the needed spatial prices at lot widths before charging stripe vertical rates.

-/

section
variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]
variable [Switch] [Kit] [Releases]
variable [FinalInsertion.Collars]

open Releases

/-- The wide width before vertical posting. -/
abbrev showWidth := steps 0.04 800.8

/-- Width for finer brush masks and kernel coefficients. -/
abbrev detailWidth := steps 0.977 800.9

abbrev stand (i : Port) := Box.jet (station i).U showWidth
abbrev detail (i : Port) := Box.jet (station i).U detailWidth

/-- Branch's appointment time. -/
def whenDue (i : Port) (j : CueNo) := (grid i).focus ((book i).date j)
/-- Mask of that appointment, allowing bin-advertised slope. -/
def bin (i : Port) (j : CueNo) := (grid i).mask ((book i).date j)

/-- Vertical slope to issue. -/
def ad (k : Fin 14) (i : Port) (j : CueNo) : 𝓡 :=
  if k = Part.kick.index then tangentSlope α ((grid i).aim ((book i).date j))
  else (shots i j 0 k).slope

/-- Through the lot, including off-aperture. -/
class Notice : Prop where
  schedule (i) : Varies (whenDue i)
  timing (i j) : whenDue i j ∈ focusRange
  mask (i) : Bill (stand i) (bin i) 1
  range (i j) : ∀ x ∈ (station i).U, bin i j x ∈ Icc 0 1
  collar (i j) : ∀ x ∈ (station i).U, bin i j x ≠ 0 → 0.4 ≤ (station i).collar x
  slope (k i) : Varies (ad k i)
  bound (k i j) : ‖ad k i j‖ ≤ kp 1.642
  exact_ad (k i j) : ∀ x ∈ (station i).U, bin i j x ≠ 0 →
    ad k i j = (shots i j x k).slope
  swing (k i j) : ∀ x ∈ (station i).U, ∀ y ∈ (station i).U,
    ‖(shots i j x k).slope - (shots i j y k).slope‖ ≤ kp 0.87
  dose (k i) : Bill (stand i) (fun j x => (shots i j x k).dose) (spn 1.062)
  focus (i j) : ∀ x ∈ (station i).U, (aim i j x).OK
  exact_time (i j) : ∀ x ∈ (station i).U, whenDue i j = (aim i j x).time
  panel (i) : Bill (stand i) (aim i) (kp 1.642)
  peak (i) : Bill (stand i) (fun j x => (aim i j x).r) tall
  axis (i) : Bill (stand i) (fun j x => (aim i j x).D) (spn 1.062)
  lens (i) : Bill (stand i) (fun j x => (aim i j x).L) (spn 1.062)

  soft (i k) : Bill (detail i) (fun j => (book i).weak j k) 1
  soft_range (i j k) : ∀ x ∈ (station i).U, (book i).weak j k x ∈ Icc 0 1
  permission (i j k) : ∀ x ∈ (station i).U, (book i).weak j k x ≠ 0 →
    (stamp i j).Open (scene i) k x
  freight (i) : Bill (detail i) (book i).coeff Book.budget
  pin (i) : Bill (detail i) (Function.uncurry (book i).pin) Book.budget
  active (i j) : ∀ x ∈ (station i).U, (book i).Used j x →
    bin i j x = 1 ∧ ∀ k, (book i).weak j k x = 1

-- Work under common stage hypotheses.
variable [HarmonicTransfer.FarApart] [FinalInsertion.StationLaw]

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Switch] [Kit] [Releases] [FinalInsertion.Collars] in
lemma showStay {i : Port} {x v} (hx : x ∈ (station i).U) (hv : v ∈ showWidth) :
    x + v ∈ (station i).U := by
  refine FinalInsertion.StationLaw.stableU (station i) ?_ ?_ hx
  · rw [add_sub_cancel_left]
    exact hv.1.trans (by tfast)
  · rw [Pi.add_apply, add_sub_cancel_left]
    exact hv.2.trans_lt (by tfast)

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Switch] [Kit] [Releases] [FinalInsertion.Collars] in
lemma showRegion (i : Port) : DiscRegion 𝓡 (station i).U showWidth :=
  steps_region fun _ hx _ => showStay hx
end

/-!
## Vertical placement agreement

API for static weave, after issuing K's marker data. We rely only
on placement well inside both port and branch cores.

-/

section
variable [Scale] [Params] [LaunchLabels.Address] [BufferedCylinder.Day] [Act]
variable [Switch] [Kit] [Releases] [Stripe]
variable [FinalInsertion.Marker]

/-- Post the advertised slope wherever we have to. -/
class Lit : Prop where
  core (i j) {x} : x ∈ (station i).patch 0.02 → 0.9 ≤ Stripe.guard j (x 2) →
    FinalInsertion.Marker.lamp (x 2) = 1 ∧ FinalInsertion.Marker.focus (x 2) = whenDue i j ∧
      ∀ k, slant k x = ad k i j
end

/-!
## Window and payments through the recipe

What we need about recipe apertures to return the pressure
signal through the last wave writing and the previous passes.
-/

section
variable [Scale] [Params] [Switch] [Kit]
variable [BufferedCylinder.Day] [Act] [Material.Farm] [LaunchLabels.Address]

/-- One common window for writing. Each antenna uses the window;
in replay it appears squared. -/
class Radiator where
  window : FinalInsertion.Ang → 𝓡

variable [Radiator] [FinalInsertion.Room] [FinalInsertion.Stage]
  [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
variable [Releases] [Stripe] [Apt.Antenna]
/-- Slot script in use and exactly as prescribed. -/
structure Realized (i : Port) (j : CueNo) (z : Stop) : Prop where
  world : z ∈ (FinalInsertion.flag false).S
  label : z.1 ∈ U i
  live : Apt.Live z
  shots : (Sharp.roll 0 z).1 = shots i j z.1
  focus : Apt.focus z = aim i j z.1

open Radiator Stripe Releases Apt.Antenna

/-- Window normalization, and pointwise license and amplitude
contracts. -/
class Radiant : Prop where
  ni : NearlyInternal window
  line {θ η} : (∀ a : Fin 19, a < 17 → η a = θ a) → window η = window θ
  normalized : NonlinearStack.Masks.avg Finset.univ.toList (fun θ => (window θ) ^ 2) 0 = 1
  lane {i j x} : Cue i j x → x ∈ FinalInsertion.lanes
  script {i j x} : Cue i j x → ∀ θ, window θ ≠ 0 → Realized i j (x, θ)
  amps {i j x} : Cue i j x → ∀ θ,
    plus (x, θ) = window θ ∧
    minus (x, θ) = mark j (x 2) * (book i).coeff j x * window θ ∧
    ∀ β : Ports.Line, NearlyInternal β →
      drive β (x, θ) = mark j (x 2) *
        total (fun k => (book i).pin j k x * Switch.signal β k) * window θ
  idle {x} : (¬ ∃ i j, Cue i j x) → ∀ θ,
    minus (x, θ) = 0 ∧ ∀ β, drive β (x, θ) = 0
end

/-!
## Label-width ticks

Short levers for charging differences through the static weave
and at nearby angle-license tests. Tick exponent −.92; leaves room
against horizontal width exponent −.04.
-/

section
variable [Scale] [Params]

lemma loom_region : DiscRegion 𝓡 univ loomWidth :=
  steps_region (by simp)

lemma thread_region : DiscRegion 𝓡 univ threadWidth :=
  steps_region (by simp)

abbrev tick := cpowN (Expo.κ * (-0.92))

lemma tick_ne : tick ≠ 0 := (cpowN_pos _).ne'

variable [HarmonicTransfer.FarApart]

lemma thread_loom : threadWidth ⊆ loomWidth := steps_subset (by tfast) le_rfl

lemma tick_lt : ‖tick‖ < 1 := by tfast

variable {x y : AsymptoticVector3}

lemma Nearby.norm (h : Nearby x y) : ‖y - x‖ ≤ kp (-0.979) :=
  (norm_asymptoticVector3 _).trans_le (max_le h.1 (h.2.trans (by tfast)))

lemma Nearby.slow (h : Nearby x y) : tick⁻¹ • (y - x) ∈ loomWidth := by
  constructor
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left h.norm (norm_nonneg _)).trans (by tfast)
  · rw [Pi.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)).trans (by tfast)

lemma Nearby.diff {f : AsymptoticVector3 → 𝓡} (h : Nearby x y) (hf : Tab slowBox f 1) :
    ‖f y - f x‖ < 1 :=
  (hf.jet_diff loom_region trivial y tick tick_ne tick_lt h.slow).trans_lt
    ((mul_one _).trans_lt tick_lt)
end

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
