module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Traverse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Reel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.SingleAngleApertures
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Canvas
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.WaveStackInsertion
import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# K forecast: chamber promises and stroke shipping criterion

The parts of the K forecast that need the individual leading apertures.
Paper III §§RR, RY, RZ. As for the symbol chamber, the leading
deformation pair uses the relative rate component. Only need slices
where the station has been assigned.

At a station, publish **through its own slots**:

* cheap gradient increments and axial alignment;
* vertical-panel tilt at the late epochs on the watch, for nonblank
  slots (or small axial slip data);
* static-shift tests and critical-shear tests at the station's
  last node.

Here shear and tilt answer different questions. The shear test looks
at strain forecast along particles on a short time interval for the RY estimate.
The vertical-panel test (tilt) is for packets with cheap through-lane
rates in RR, across a long range of times, not just a shear window.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set DifferentialLayer Cadence
open BufferedCylinder (Day Hall)
open VR (bill)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Leader
open Vertical

/-- Relative leader array; only used on some slots and regions. -/
abbrev Frame := Fin 18 → VR.Pt → DifferentialLayer.Defo 𝓡

/-- Relative velocity gradient. -/
def strain (f : DifferentialLayer.Defo 𝓡) : AsymptoticMatrix3 := f.2 * f.1⁻¹

def panel (F : Frame) (x : AsymptoticVector3) : Panel where
  F j θ t := (F j (t, x, θ)).1
  B j θ t := DifferentialLayer.beta (F j (t, x, θ))

variable [p : Params]

section Slit
open PortEnvironment Ports RankOneShear
open Real (exp)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

/-- RY assay: a short real strip with backward extension. Geometry is
needed throughout `I`. Either the gauge `C` is small enough that
no shear is needed, or the sharp width applies throughout. -/
structure Slit (I : Set 𝓡) (C : 𝓡) : Prop where
  small : ‖C‖ ≤ exp (-1.089 * p.B 700)
  length : ∀ s ∈ I, ∀ t ∈ I, ‖s - t‖ ≤ exp (-1 * p.B 700)
  width : ‖C‖ ≤ exp (-2 * p.B 700) ∨ ∀ t ∈ I, C ∈ Launch.K.dial.width t

namespace Slit

variable [HarmonicTransfer.FarApart]

abbrev r : 𝓡 := cpowN (p.B 620)
def along (s : Strip) (C : 𝓡) :=
  Icc (s.center - C * r ^ 4) s.center ∪ s.I

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] in
private lemma span {s : Strip} {C t} (ht : t ∈ along s C) (hw : |s.width| ≤ C) :
    ‖t - s.center‖ ≤ ‖C‖ * ‖r‖ ^ 4 := by
  rcases ht with ⟨lo, hi⟩ | ⟨z, hz, rfl⟩
  · rw [norm_sub_rev, ← norm_pow, ← norm_mul]
    exact norm_mono (sub_nonneg.mpr hi) (sub_le_comm.mp lo)
  · rw [Strip.tick, add_sub_cancel_left, norm_mul]
    exact mul_le_mul ((norm_abs_eq_norm _).symm.trans_le (norm_mono (abs_nonneg _) hw))
      ((MovingDomain.norm_le_of_slit hz).trans (by tfast)) (norm_nonneg _) (norm_nonneg _)

abbrev dial := Launch.K.dial

private lemma narrow {s C} (hw : |s.width| ≤ C) (hc : ‖C‖ ≤ exp (-1.089 * p.B 700))
    (h : ‖C‖ ≤ exp (-2 * p.B 700) ∨ ∀ t ∈ along s C, C ∈ dial.width t) : Slit (along s C) C where
  small := hc
  length x hx y hy :=
    (um_trans' (span hx hw) (span hy hw)).trans
      ((mul_le_mul_of_nonneg_right hc (by tfast)).trans (by tfast))
  width := h

private lemma of_width (ok : dial.OK) (s : Strip)
    (hs : s.center ∈ hours) (hw : s.width ∈ dial.width s.center) :
    Slit (along s |s.width|) |s.width| := by
  have hr := reach_pos s.center
  have hu := reach_le_one hs
  have md : ‖dial.beacon‖ = exp (1.09 * p.B 700) := by
    simp only [dial, Launch.dial, Launch.light, norm_cpowN]
  have fee : ‖|s.width|‖ ≤ reach s.center * exp (-1.089 * p.B 700) := by
    rw [norm_abs_eq_norm]
    refine ((ok.norm_le hw).trans (ok.span_le _)).trans ?_
    rw [mul_div_assoc, md]
    exact mul_le_mul_of_nonneg_left (by tfast) hr.le
  refine narrow le_rfl (fee.trans (mul_le_of_le_one_left (by tfast) hu)) ?_
  rcases hw with h | ⟨k, hk, hh⟩
  · left
    have load : dial.load = exp (p.B 1050) := by simp [dial, Launch.dial, Launch.shade]
    rw [norm_abs_eq_norm]
    refine le_trans h.le ?_
    rw [Dial.base, load]
    exact (div_le_div_of_nonneg_right hu (by tfast)).trans (by tfast)
  · right
    intro t ht
    refine Or.inr ⟨k, ok.level_near hk ?_, by rwa [abs_abs]⟩
    refine (span ht le_rfl).trans_lt
      ((mul_le_mul_of_nonneg_right fee (by tfast)).trans_lt ?_)
    rw [mul_assoc]
    exact (mul_lt_mul_iff_right₀ hr).mpr (by tfast)

/-- Extend backwards at the cost of the gauge: `r` is the reserve,
so both length and shear bounds on the extended strip matter. -/
lemma choose (ok : dial.OK) (s : Strip)
    (hs : s.center ∈ hours) (hw : s.width ∈ dial.width s.center) :
    ∃ C, 0 < C ∧ |s.width| ≤ C ∧ Real.exp (-p.B 995) ≤ ‖C‖ ∧ Slit (along s C) C := by
  let c := cpowN (-p.B 995)
  have hc : 0 < c := cpowN_pos _
  have e := norm_cpowN (-p.B 995)
  rcases le_total c |s.width| with h | h
  · exact ⟨_, hc.trans_le h, le_rfl, e.symm.trans_le (norm_mono hc.le h), of_width ok s hs hw⟩
  · exact ⟨c, hc, h, e.symm.le, narrow h (by tfast) (.inl (by tfast))⟩

end Slit

end Slit

def d (e : AsymptoticVector2) := mk3 ![-e 1, e 0] 0

/-- Tiny axial beta increments, including zero.
When the orientation image is expensive one needs better increments. -/
def Faint (pnl : Panel) (e : AsymptoticVector2) (s : Fin 17) (L : Set 𝓡) (θ : VR.Ang) : Prop :=
  ∀ η ∈ Panel.fiber s θ, ∀ t ∈ L,
    ‖pnl.B s.succ η t - pnl.B s.castSucc η t‖ * ‖pnl.F s.succ η t *ᵥ d e‖ ≤
      (bill 705)⁻¹

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [WindingPlacement.Interlude]

abbrev slab := LaunchDepth.Track.screen t2 nodeV

def watch : Relay.Watch := ⟨t2.start nodeV, Slot.last⟩
abbrev turn := t1.gate nodeB
abbrev hot := Panel.hot watch turn
abbrev WL := Icc turn Slot.last

/-- Relative strain fee: through any number of nodes, at every film time. -/
abbrev strainFee (t : 𝓡) := Real.exp (1.096 * p.B 700) / d₂ false nodeV t

abbrev Tilt (pnl : Panel) (e : AsymptoticVector2) (s : Fin 17) (θ : VR.Ang) (pitch) (focus) :=
  Faint pnl e s hot θ ∨
  pnl.Clocked s hot θ pitch ∨
  (s = 16 ∧ pnl.Focused watch e focus hot θ)

abbrev Shears (f : VR.Pt → DifferentialLayer.Defo 𝓡) (x : AsymptoticVector3) (θ : VR.Ang) : Prop :=
  ∀ I C, Slit I C → ∃ M, RankOneShear.Shear M ∧ ∀ t ∈ I ∩ WL,
    ‖C • strain (f (t, x, θ)) - M‖ ≤ (bill 630)⁻¹

/-- Per slot, through the chamber `U` (e.g. a station). The inclination
test may depend on the earlier angles. The strain price here is
cumulative from node zero. -/
structure Test (r : Master.Reed) (focus : 𝓡 → 𝓡) (e : AsymptoticVector2)
    (U : Set AsymptoticVector3) (s : Fin 17) (F : Frame) : Prop where
  price (x) (hx : x ∈ U) (θ) : ∀ t ∈ slab,
    ‖strain (F s.succ (t, x, θ))‖ ≤ strainFee t
  axial (x) (hx : x ∈ U) (θ) : ∀ t ∈ watch.span,
    DifferentialLayer.beta (F s.succ (t, x, θ)) *ᵥ d e = 0
  slots (x) (hx : x ∈ U) (θ) :
    Tilt (panel F x) e s θ (fun i => r.slope i (x 2)) (focus (x 2))

/-- Static test changes, in phase coordinates. -/
structure Change (x y : AsymptoticVector3) (θ η : VR.Ang) : Prop where
  vert : y 2 = x 2
  width : ‖y - x‖ ≤ (VR.κ 0.982)⁻¹
  angles : ∀ i ≠ VR.probe, ‖η i - θ i‖ ≤ (VR.Footage.changeRate i)⁻¹

/-- Shift jacobian, on sections, with a possible time taper. -/
def H (r : Master.Reed) (u : VR.Pt → AsymptoticVector3) (a t : 𝓡)
    (x : AsymptoticVector3) (θ : VR.Ang) : AsymptoticMatrix3 :=
  1 + a • jacobianWithin univ (fun y => u (t, y, θ + r.phase y - r.phase x)) x

/-- Taper is full, except near the gate. -/
def Taper (a t : 𝓡) :=
  a = 1 ∨ (t ∈ (LaunchDepth.Track.pairBand t2) nodeV ∧ a ∈ Icc (0 : 𝓡) 1)

/-- End of chamber: static pull-right geometry. -/
structure Moves (r : Master.Reed) (u : VR.Pt → AsymptoticVector3) (U : Set AsymptoticVector3)
    (j : Fin 18) (F : Frame) : Prop where
  rel {x y θ η} (hx : x ∈ U) (hy : y ∈ U) (h : Change x y θ η)
      (a) : ∀ t ∈ slab, Taper a t →
    let G x θ := (F j (t, x, θ)).1 * (H r u a t x θ)⁻¹
    ‖(G y η - G x θ) * (G x θ)⁻¹‖ ≤ (bill 702)⁻¹

/-- The chamber deliverables, in a station's own slots `[lo,hi)`. -/
structure Fit (r : Master.Reed) (focus : 𝓡 → 𝓡) (e : AsymptoticVector2)
    (U : Set AsymptoticVector3) (lo hi : Fin 18) (F : Frame)
      (u : VR.Pt → AsymptoticVector3) : Prop where
  test (s : Fin 17) : lo ≤ s.castSucc → s.succ ≤ hi → Test r focus e U s F
  moves : Moves r u U hi F
  shear (x) (hx : x ∈ U) (θ) : Shears (F hi) x θ

/-! ## Global shift and phase widths -/

/-- Jet directions in (unsectioned) phase coordinates.
These are for the `Visc.VR` film. -/
def dirs (b z : ℝ) : Set VR.Pt :=
  {p | ‖p.1‖ ≤ Real.exp (-b) ∧
    ‖hor p.2.1‖ ≤ (VR.κ 0.981)⁻¹ ∧ ‖p.2.1 2‖ ≤ z⁻¹ ∧
    ∀ i, ‖p.2.2 i‖ ≤ (VR.angular i)⁻¹}

/-- Reel shift across the whole workspace. -/
structure Shift (r : Master.Reed) (Ω : Set AsymptoticVector3)
    (u : VR.Pt → AsymptoticVector3) : Prop where
  reg : RegularOn u (VR.scope slab Ω)
  rates : ∃ b A, ∀ z ∈ VR.scope slab Ω, JetBound (dirs b (bill 875)) u z A
  period (z) : z ∈ VR.scope slab Ω → ∀ i, u (z + (0, 0, Pi.single i 1)) = u z
  probe (z) : z ∈ VR.scope slab Ω → ∀ w, u (VR.cycle z w) = u z
  flat (z) : z ∈ VR.scope slab Ω → u z 2 = 0
  tiny (z) : z ∈ VR.scope slab Ω → ‖u z‖ ≤ (bill 823.1)⁻¹
  H_fee {x} (hx : x ∈ Ω) (θ a) : ∀ t ∈ slab, Taper a t →
    ‖H r u a t x θ‖ ≤ bill 814 ∧ ‖(H r u a t x θ).det - 1‖ ≤ (bill 702)⁻¹
  pay {x y θ η} (hx : x ∈ Ω) (hy : y ∈ Ω) (h : Change x y θ η) :
    ∀ t ∈ slab, ∀ i,
      ‖Master.freq i * (r.axis (x 2) ⬝ᵥ hor (u (t, y, η) - u (t, x, θ)))‖ ≤
        (bill 702 * VR.sticker i)⁻¹

end Leader

/-! ## Reading chambers from the stack -/

section
open NonlinearStack

/-- Global static shift for port stations, untapered. -/
class Curtain where
  u : VR.Pt → AsymptoticVector3

variable [Room]

abbrev Columns := Fin 18 → DifferentialLayer.Defo Room.world.Sym

/-- Frame restricted to the station is what matters. -/
def read (c : Columns) : Leader.Frame := fun j z =>
  Room.world.pathF z.2 (c j) z.1

variable [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Encore] [Act] [WindingPlacement.Interlude]
  [LaunchLabels.Address] [Material.Farm]
  [Stage] [Marker]

/-- Station protocol for slots before 2; no static shift. -/
def Quartz (c : Columns) : Prop :=
  ∀ s : Station, s.isPort = false →
    Leader.Fit Stage.reed Marker.focus s.e s.U 0 2 (read c) 0

variable [Curtain]

class Hangs : Prop where
  shift : Leader.Shift Stage.reed (yard 8) Curtain.u
  support : ∀ z ∈ VR.scope Leader.slab (yard 8),
    Curtain.u z ≠ 0 → z.2.1 ∈ yard 7.2 ∩ litPort 0.9

/-- Station protocol for slots from 2; global static shift. -/
def Silk (c : Columns) : Prop :=
  ∀ s : Station, s.isPort = true →
    Leader.Fit Stage.reed Marker.focus s.e s.U 2 17 (read c) Curtain.u

end

/-!
## Motion prices through a K chain at an active-lane point

The ratio uses `PressureFeedback.Atlas.weight` through the early slab; a unit weight
through the late slab. In the latter we are allowed several rounds
of squaring the motion costs.

The criterion is directly on strain (velocity gradient relative
to the root). Through the early slab this pays for all kicks at a
tiny cost because the price decays inversely with the dipped depth.
-/

namespace Haul
open MovingDomain
open Real (exp)
open Leader (slab turn watch WL strain strainFee)

variable [p : Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]

abbrev launch := watch.start
abbrev early := slab ∩ Iic turn
abbrev late := slab ∩ Ici turn

abbrev Route := 𝓡 → DifferentialLayer.Defo 𝓡

abbrev basis (f : Route) := fun t => (f t).1
abbrev speed (f : Route) := fun t => (f t).2

/-- One increment (including blanks via the zero kick). -/
def Link (f g : Route) :=
  ∃ s : Stroke, s.Good slab ∧ basis f = s.F ∧
    EqOn (basis g) (s.child launch) slab ∧
    EqOn (speed g) (s.rate launch (speed f)) slab

structure Budgeted (f : Route) : Prop where
  early : Afford early (Atlas.weight nodeV) (exp (p.B 501)) (basis f)
  late : Afford late (fun _ => 1) (exp (p.B 701)) (basis f)
  cost : ∀ t ∈ slab, ‖f t‖ ≤ exp (p.B 811.5)

variable [InsertionBounds]

/-- The early/late accounting and budget through a finite chain.
The early slot fee is small because even at the dip the film is still
running at very deep scale. -/
class Shipper : Prop where
  times : watch.span ⊆ slab
  slit : WL ⊆ slab
  price (t) : strainFee t ∈ Icc 0 (bill 700 ^ 2)
  cheap : ∀ t ∈ early, strainFee t ≤ (bill 700 ^ 2)⁻¹
  weight (t) : Atlas.weight nodeV t ∈ Icc 1 (exp (p.B 811.2))
  mono : Monotone (Atlas.weight nodeV)
  depth (t) : t ≤ turn → exp (4 * p.B 700) ≤ d₂ false nodeV t
  budget : ∀ x ∈ yard 8 ∩ WindingPlacement.active, ∀ {n : ℕ}, n ≤ 17 →
    ∀ f : Fin (n + 1) → Route,
      EqOn (basis (f 0)) (fun t => MovingDomain.frame InsertionBounds.base.Y (t, x)) slab →
      (∀ i, ∀ t ∈ slab, ‖strain (f i t)‖ ≤ strainFee t) →
      (∀ i, ∀ t ∈ slab, (basis (f i) t).det = 1) →
      (∀ i : Fin n, Link (f i.castSucc) (f i.succ)) →
      ∀ i, Budgeted (f i)

end Haul

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
