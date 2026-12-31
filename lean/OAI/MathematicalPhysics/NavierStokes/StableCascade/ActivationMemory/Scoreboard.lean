module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Header
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Moors
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ShellMeasurement.ViscositySensorReadings
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Cargo
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lilt
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Chronicle


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.ActivationMemory

open Set Filter
open Analysis.AsymptoticField RegularStages Chamber
open Activation Main PhysicalCascade
open scoped FastCol FastNormed FastVector ContDiff

variable [Scale] [p : Params]

abbrev Fax := CapsuleExposure.Fax.X
abbrev VF := R3 → R3
abbrev Movie := ℝ → VF

abbrev L := AmbientField.P
abbrev done (i : ℕ) := lastTime i

abbrev fee := Real.exp (p.B 530)

/-- The high-pass bill for the two parts of a fax as a whole. -/
structure Bill (a b : Hyper ℝ) (g : Hyper ℝ → ℝ) (f h : Fax) : Prop where
  cost (t) : g t * ‖SmTime.trace (f + h) t‖ ≤ fee
  off (t) : t ∉ Icc a b → SmTime.trace (f + h) t = 0
  notch (j) : ShellMeasurement.delta j f = 0

/-- A fax given literally by the box velocity of z during J (and zero otherwise). -/
structure Print (i) (r : ℝ) (J : Set ℝ) (z : Movie) (f : Lilt.Fax i) : Prop where
  shows (t) : t ∈ J → ⇑(f t) = CavityDisplay.box (L i) r (z t)
  off (t) : t ∉ J → f t = 0

abbrev r₀ (i : ℕ) := (cash 210.6 i)⁻¹
abbrev firstPrint (i) := Print i (r₀ i) Lilt.side
abbrev secondPrint (i) := Print i (R.r i) (R.window i)

abbrev all (i) := Icc Lilt.start (done i)
abbrev base (i) (H) := Load.mk (fun _ => vpow (-2) i) 1 H
abbrev change (h) := Load.mk 0 0 h

section

variable [Tests.Cuts]

abbrev era (i) := Ioo Lilt.start (limit.seq i)
abbrev release := Tests.tb + Tests.margin

abbrev dates (a b : Hyper ℝ) := 0.133 ≤ a ∧ b ≤ Tests.foamEnd

abbrev Sequence := ℕ → ℕ → Cad ℝ
abbrev profile (i : ℕ) (w : Sequence) : ℝ → ℝ := w i 0

structure Discount (a b : Hyper ℝ) (g : Hyper ℝ → ℝ) : Prop where
  dates : dates a b
  lower (t) : 1 ≤ g t

/-- Witness of a high-pass temporal profile within memory times. -/
structure Cue (a b : Hyper ℝ) (g : Hyper ℝ → ℝ) (w : Sequence) : Prop
    extends Discount a b g where
  witness : ∃ e, Tests.IsWitness a b g e w

abbrev play (i) (w : Sequence) (F : VF) := fun t => profile i w t • F

/-- Rate for smooth data pricing through all orders in memory times. -/
abbrev fair (i) := cash 208.5 i

def Mild (i : ℕ) (H : Movie) : Prop :=
  ∀ k, JetBoundOn k 2 (fair i)⁻¹ (Function.uncurry H) (era i ×ˢ univ) (fair i)

abbrev basic (i) := cash 208 i

structure Pipe (i) (F : VF) : Prop where
  per : IsPer (L i) F
  div : coordDivergence F = 0
  bill (k) : JetBoundOn k 2 (fair i)⁻¹ F univ (fair i)

/-- A literal trajectory at actual scale: linearization `z` about **vorticity**
`u` with imposed velocity `H`. The variation thereof is a single-mode
probe (`F` the spatial factor). -/
structure Live (i) (w : Sequence) (z : Movie) (f h : Lilt.Fax i)
    (H u : Movie) (F : VF) : Prop where
  sol : Linearized (L i) (base i H) u (change (play i w F)) z (all i)
  start : z Lilt.start = 0
  quiet (t) : t ∈ era i → coordDivergence (u t) = 0 ∧ coordDivergence (H t) = 0
  price (t) : t ∈ era i → (∀ x, ‖u t x‖ ≤ basic i) ∧
    bcNorm 1 (vel (L i) (base i H) u t) ≤ basic i
  mild : Mild i H
  pipe : Pipe i F
  first : firstPrint i z f
  second : secondPrint i z h

def Faint (z : RepresentativeSequence Movie) (t : RepresentativeSequence ℝ) : Prop :=
  ∀ x : RepresentativeSequence R3, Rapid fun i => z i (t i) (x i)

def Returns (z : RepresentativeSequence Movie) : Prop :=
  Faint z release.seq → ∀ t, (Ev i, t i ∈ Icc (release.seq i) (done i)) → Faint z t

/-- Literal trajectories with persistence of smallness after release give cancellation. -/
class Resonance : Prop where
  bill {a b g w} {z : RepresentativeSequence Movie} {u v : Fax} {f h} :
    Cue a b g w → Represents f u → Represents h v →
    (Ev i, ∃ H u F, Live i w (z i) (f i) (h i) H u F) →
    Returns z → Bill a b g u v

end

/-! ## Pre-activation literal trajectory -/

def blank {i} (sky : Lilt.Sky i) :=
  sky.2 = (1, 1) ∧ ‖sky.1‖ ≤ (high 951 i)⁻¹

abbrev ring {i} (d : Lilt.Bell i) : Lilt.Sky i := (d, 0)

section
variable [Overture] [Screens] [Almanac]

abbrev Slip (i) (u : Movie) (m : R.Mesh i) :=
  R.Slip i (u Lilt.stop - curl m)

/-- Pre-activation literal trajectory. -/
structure Prelude (i) (sky : Lilt.Sky i) (d : Lilt.Bell i)
    (u z : Movie) (f : Lilt.Fax i) (m n : R.Mesh i) : Prop where
  sol : Linearized (L i) (base i (Lilt.drift sky)) u (change (Lilt.breeze d)) z Lilt.times
  start : z Lilt.start = 0
  div (t) : t ∈ Lilt.side → coordDivergence (u t) = 0 ∧ coordDivergence (Lilt.drift sky t) = 0
  cheap (t) : t ∈ Lilt.side →
    (∀ x, ‖u t x‖ ≤ (big 990 i)⁻¹) ∧ bcNorm Lilt.order (u t) ≤ high 947 i
  first : firstPrint i z f
  baseSlip : Slip i u m
  tangentSlip : Slip i z n

/-- Get the pre-activation literal trajectory given representatives.
Allows a specified tiny slip between vorticity and the curl of the wake
payload, also at the tangent level. -/
class Echo [Width] [CapsuleExposure.Gates] [WakeConstruction.Palette] : Prop where
  writes {s p x y sky} {d : ∀ i, Lilt.Bell i} :
    (ControllerOperation.Main.dry s p).At x y →
    Represents sky x.val → Represents (fun i => ring (d i)) x.vel → (Ev i, blank (sky i)) →
    ∃ f m n, Represents f y.vel.1 ∧ Represents m y.val.2 ∧ Represents n y.vel.2 ∧
      (Ev i, ∃ u z, Prelude i (sky i) (d i) u z (f i) (m i) (n i))

end

/-! ## At a green play -/

variable [Tests.Cuts]

abbrev input (q : FrameRegistration.Fields) :
    FrameRegistration.Feed.X × AmbientField.Wall.X := (AssayBounds.narrow q, 0)

wvariable Running District

/-- At a green play we can send a through-probe down Main.
Here the response is also spelled out in terms of `Spin`. -/
class Clearing : Prop where
  green {m f} :
    Valid m f → Green m f.head.val →
    f.sky.val = (0, 1, 1) ∧ f.envWall.val = 0 ∧
    ∀ {a b g q}, Discount a b g → Tests.Witness a b g q →
    ∃ ds dw dp dk db,
      AmbientField.StageMaps.main.At ((f.feed.val, f.envWall.val), input q)
        ⦗(f.sky.val, ds), (f.air.r.val, dw)⦘ ∧
      WakeConstruction.Spin m.main f.z.val (f.sky.val, ds) (f.land2.val, 0) 0
        (AssayBounds.spinOut f, dp) (f.brush.r.val, dk) ∧
      Engine.run.At ⦗(f.brush.r.val, dk), (f.air.r.val, dw)⦘ (f.burn.val, db) ∧
      Bill a b g dp db

end StableCascade.ActivationMemory

namespace StableCascade.ActivationMemory

open Analysis.AsymptoticField Tests Activation Set PhysicalCascade

variable [Scale] [p : Params]

omit p in
lemma one_lt_done (i) : 1 < done i := (Age.R.good i).one_lt_last

variable [Cuts]

/-- Memory bounds use a short segment extending beyond the probe.
Release is at its right endpoint; there is still clearance before
the end of the era. -/
structure Timing (i : ℕ) : Prop where
  long : Lilt.stop < release.seq i
  more : release.seq i < limit.seq i
  short : limit.seq i < 1

namespace Timing

variable {i : ℕ} (h : Timing i)
include h

lemma before : limit.seq i < done i := h.short.trans (one_lt_done _)

lemma sub : era i ⊆ all i := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right h.before.le)

end Timing

lemma foam_lt_release : foamEnd < release := by
  unfold foamEnd release
  linarith [margin_pos]

lemma seq_dates {a b} (h : dates a b) :
    Ev i, 0.133 ≤ a.seq i ∧ b.seq i < release.seq i := by
  have l : Hyper.mk (fun _ => 0.133) ≤ a := (Hyper.std_ofScientific ..).trans_le h.1
  have r : b < Hyper.mk release.seq := by rw [Hyper.mk_seq]; exact h.2.trans_lt foam_lt_release
  transfer i [l, r]; exact ⟨l, r⟩

lemma tb_lt_foam : tb < foamEnd := by unfold foamEnd; linarith [margin_pos]

lemma release_lt_limit : release < limit := by unfold release limit; linarith [margin_pos]

variable [Cuts.OK]

lemma foam_lt_right : foamEnd < right :=
  foam_lt_release.trans (release_lt_limit.trans limit_lt_right)

lemma timing : Ev i, Timing i := by
  have hs : Hyper.mk (fun _ => 0.18) < Hyper.mk release.seq := by
    rw [Hyper.mk_seq]
    exact (Hyper.std_ofScientific ..).trans_lt (tb_lower.trans (tb_lt_foam.trans foam_lt_release))
  have hg : Hyper.mk release.seq < Hyper.mk limit.seq := by
    simpa only [Hyper.mk_seq] using release_lt_limit
  have he : Hyper.mk limit.seq < 1 := by
    rw [Hyper.mk_seq]
    exact limit_lt_right.trans (right_lt.trans (by norm_num))
  transfer i [hs, hg, he]
  exact ⟨hs, hg, he⟩

end StableCascade.ActivationMemory

namespace StableCascade.ActivationMemory

open Analysis.AsymptoticField RegularStages AssayBounds Tests Set
open scoped FastNormed FastVector FastCol

variable [Scale] [Params] [Cuts]

/-- Main response to a high-pass probe obeys the weighted estimate;
it's zero outside, in particular in the cavity. -/
def Shimmers [Width] (T : Response) : Prop :=
  ∀ (g : Hyper ℝ → ℝ), (∀ t, 1 ≤ g t) → ∀ a, Witness foamStart foamEnd g a →
    EqOn (drift T (wide a)) 0 (Icc foamStart foamEnd)ᶜ ∧
    ∀ t, g t * ‖drift T (wide a) t‖ ≤ fee

variable [Cuts.OK]

private lemma wide_eq {g} {a : FrameRegistration.Fields} (hw : Witness foamStart foamEnd g a) :
    wide a = narrow (MCad.post FrameRegistration.resize a) := by
  have h : MCad.fromTime Tests.right a = 0 := by
    refine MCad.ext fun t => ?_
    rw [MCad.fromTime_apply, MCad.zero_apply]
    split
    · refine hw.support (fun ht => not_lt_of_ge ht.2 (foam_lt_right.trans_le ?_))
      assumption
    · rfl
  rw [wide, h]
  rfl

wvariable Clearing

/-- The estimate on the response: identify it via `OnReed` after
restricting the early high-pass input from wide to narrow. -/
lemma Clearing.foam [HarmonicTransfer.FarApart] [HarmColShift] {m f T}
    (hv : Valid m f) (hg : Green m f.head.val) (h : OnReed m f T) :
    Shimmers T := by
  intro g lower a probe
  let q := MCad.post FrameRegistration.resize a
  have w : Witness foamStart foamEnd g q := probe.post _ FrameRegistration.norm_resize_le_one
  obtain ⟨-, dry, send⟩ := Clearing.green hv hg
  obtain ⟨ds, dw, dp, dk, db, air, spin, last, bill⟩ :=
    send ⟨⟨by norm_num [foamStart], le_rfl⟩, lower⟩ w
  obtain ⟨s, z, p, k, b, A, S, V, H⟩ := h (0, narrow q, 0)
  rw [dry] at air
  obtain ⟨rfl, rfl⟩ : ds = s ∧ dw = z := Prod.mk.inj
    (congrArg Dot.vel (air.unique A))
  obtain ⟨hp, hk⟩ := spin.unique S
  obtain rfl : dp = p := (Prod.mk.inj hp).2
  obtain rfl : dk = k := (Prod.mk.inj hk).2
  obtain rfl : db = b := (Prod.mk.inj (last.unique V)).2
  rw [wide_eq probe, show drift T (narrow q) = _ from H]
  exact ⟨fun _ => bill.off _, bill.cost⟩

end StableCascade.ActivationMemory

end

end OAI.MathematicalPhysics.NavierStokes
