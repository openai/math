module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.NI


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages
open Analysis.AsymptoticField
open scoped FastNormed FastCol

variable [Scale]

section
variable [Params] [Width] [Activation.Screens]

class District where
  Green : Mode → Head.X → Prop

export District (Green)

/-- Invisible home play after tuning and seating (IV RC).
Not yet requiring actualization without a launch override. -/
class Epoch where
  mode : Mode
  film : Film

/-- Meter target: controls to launch coefficients. -/
class Target where
  meter : (ControllerOperation.Meter Width.panel).X

/-- Input quiet except packet. -/
structure Quiet (f : Film) : Prop where
  vis : f.vis.val = 0
  power : f.power.val = 0
  x : f.x.val = 0
  u : f.u.val = 0
  k : f.k.val = 0
  j : f.j.val = 0
  d : f.d.val = 0
  w : f.w.val = 0

variable [District] [Epoch] [Target]

/-- Hinge conditions (not including the tie to GS seeds). -/
structure AtHome (f : Film) : Prop extends Quiet f where
  staticTape : f.head.vel = 0
  packet : f.give.val.2.2 = f.packet.val
  residual : ‖f.give.val - f.port.val‖ ≤ Real.exp (-Budget.vp 936)
  launch : ∀ i, |cget f.z.val i| ≤ 1

/-- Authorization on Green. -/
structure Header (m : Mode) (f : Film) : Prop extends Quiet f where
  literal : m.override = none
  meter : ‖f.meter.val - Target.meter‖ ≤ Real.exp (-0.1 * Budget.vp 936)
  mismatch : ∀ t ∈ Set.Ico 0 1, ‖f.beam.val.1 t‖ ≤ Real.exp (-0.1 * Budget.vp 936)

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet]
  [CapsuleExposure.Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]

class Epochal : Prop extends AtHome Epoch.film where
  valid : Valid Epoch.mode Epoch.film

class Plateau : Prop where
  header {m f} : Valid m f → Green m f.head.val → Header m f
  green {m x} : (∀ f, Valid m f → f.head.val = x → Header m f) → Green m x

end

/-! ## Measuring realization of sharp launch prescriptions

We use an NI-linear prescription on the unit ball: sparked launch
coefficient (launch caused by a unit actuator input).
`MeterLaw` gives the accuracy achieved for this prescription by the
actual play at any green fixture.
This uses a fully measured matrix, not approximation of individual
launch errors by a command-independent term.
-/

section
open Width
variable [Width]

class Trigger where
  spark : (ControllerOperation.U panel).X → (ControllerOperation.Z panel).X

variable [Trigger]
open Trigger

class TriggerLaw : Prop where
  ni : NearlyInternalOn spark {x | ‖x‖ ≤ 1}
  unit x : ‖x‖ ≤ 1 → ‖spark x‖ ≤ 1
  linear x y : ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ a b : 𝓡, ‖a • x + b • y‖ ≤ 1 → spark (a • x + b • y) = a • spark x + b • spark y

end

section
variable [Params] [Width] [Target] [Trigger]

class MeterLaw : Prop where
  unit : ‖Target.meter‖ ≤ 1
  target u : ‖u‖ ≤ 1 → cmat Target.meter u = Trigger.spark u
  near {g} : ‖g - Target.meter‖ ≤ Real.exp (-0.1 * Budget.vp 936) →
    ∀ {u}, ‖u‖ ≤ 1 → ‖cmat g u - Trigger.spark u‖ ≤ Real.exp (-0.09 * Budget.vp 936)

variable [MeterLaw] [Activation.Screens]

theorem Header.accurate {m f} (h : Header m f) {u : Act.X} (hu : ‖u‖ ≤ 1) :
    ‖cmat f.meter.val u - Trigger.spark u‖ ≤ Real.exp (-0.09 * Budget.vp 936) :=
  MeterLaw.near h.meter hu

end

/-! ## Quiet inputs and zero visibility -/

variable [Params]

theorem scaleVis_base_zero {A : VS} {v x y} (h : (scaleVis A).At ⦗v, x⦘ y)
    (hv : v.val = 0) : y.val = 0 := by
  rw [← h.val]
  change v.val • x.val = _
  rw [hv, zero_smul]

theorem scaleVis_dark (A : VS) (x : Dot A.X) :
    (scaleVis A).run ⦗0, x⦘ = 0 := by
  change ((0 : 𝓡) • x.val, (0 : 𝓡) • x.val + (0 : 𝓡) • x.vel) = _
  rw [zero_smul, zero_smul, zero_add]
  rfl

theorem scaleVis_zero {A : VS} {v x y} (h : (scaleVis A).At ⦗v, x⦘ y)
    (hv : v = 0) : y = 0 := by rw [← h.run, hv, scaleVis_dark]

variable [Width] [Activation.Screens] [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet] [CapsuleExposure.Gates]
    [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]
  {m : Mode} {f : Film}

theorem Valid.dry_base (v : Valid m f) (h : f.vis.val = 0) : f.tides.val = 0 := by
  rw [← v.feedback]
  change (f.wet0.val.1, f.wet1.val.1, f.wet2.val.1) = _
  rw [scaleVis_base_zero v.wet0 h, scaleVis_base_zero v.wet1 h, scaleVis_base_zero v.wet2 h]
  rfl

structure Dry (f : Film) : Prop where
  tides : f.tides = 0
  other : f.other = f.minus

theorem Valid.dry (h : Valid m f) (e : f.vis = 0) : Dry f := by
  have a := scaleVis_zero h.wet0 e
  have b := scaleVis_zero h.wet1 e
  have c := scaleVis_zero h.wet2 e
  constructor
  · rw [← h.feedback, Film.sendTides, a, b, c]
    rfl
  · rw [← h.other.2]
    change f.minus + f.wet0.r + f.wet1.r + f.wet2.r = _
    rw [a, b, c]
    change f.minus + 0 + 0 + 0 = _
    rw [add_zero, add_zero, add_zero]

theorem Quiet.v (q : Quiet f) (hv : Valid m f) : f.v.val = 0 :=
  ControllerOperation.quiet_drive _ _ _ _ _ _ hv.v q.u q.power

end StableCascade.RegularStages
end

/-! ## Set the actuator target

The spark prescribes a matrix. Extend linearly from the unit
ball, using normalization by the internal magnitude to check
near-internality (NI); then apply matrix representation.
-/

namespace StableCascade.DeletionComparison
open Analysis.AsymptoticField RegularStages Width
open scoped FastNormed FastCol

section
variable [Scale]

private theorem extend
    {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y]
    {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [∀ i, SeminormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    [ModelNorm X X₀] [ModelVectorSpace Y Y₀]
    {f : X → Y} (hn : NearlyInternalOn f {x | ‖x‖ ≤ 1})
    (hb : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1)
    (hl : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ∀ a b : 𝓡, ‖a • x + b • y‖ ≤ 1 → f (a • x + b • y) = a • f x + b • f y) :
    ∃ F : X →L[𝓡] Y, NearlyInternal F ∧ ‖F‖ ≤ 1 ∧ ∀ x, ‖x‖ ≤ 1 → F x = f x := by
  let m (x : X) := cmag x + 1
  let n x := (m x)⁻¹ • x
  have hp x : m x ≠ 0 := (add_pos_of_nonneg_of_pos (cmag_nonneg _) zero_lt_one).ne'
  have un x : ‖n x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (hp x)), mul_one]
    exact norm_mono_cmag (le_add_of_nonneg_right zero_le_one)

  let g x := m x • f (n x)
  have hg x y (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (a b : 𝓡) :
      g (a • x + b • y) = a • f x + b • f y := by
    set z := a • x + b • y
    have h := hl x y hx hy ((m z)⁻¹ * a) ((m z)⁻¹ * b)
    rw [mul_smul, mul_smul, ← smul_add, mul_smul, mul_smul, ← smul_add] at h
    exact (congrArg (m z • ·) (h (un z))).trans (smul_inv_smul₀ (hp z) _)
  have one x : m x • n x = x := smul_inv_smul₀ (hp x) _
  let F : X →ₗ[𝓡] Y :=
    { toFun := g
      map_add' := fun x y => by
        have h := hg _ _ (un x) (un y) (m x) (m y)
        rw [one, one] at h
        exact h
      map_smul' := fun a x => by
        have h := hg _ _ (un x) (un x) (a * m x) 0
        rw [mul_smul, one, zero_smul, add_zero, mul_smul, zero_smul, add_zero] at h
        exact h }
  have agree x (hx : ‖x‖ ≤ 1) : F x = f x := by
    show g x = _
    simpa only [one_smul, zero_smul, add_zero] using hg x x hx hx 1 0
  have bound x : ‖F x‖ ≤ 1 * ‖x‖ := by
    by_cases h : x = 0
    · rw [h, map_zero, norm_zero, norm_zero, mul_zero]
    let y := (cmag x)⁻¹ • x
    have hx := norm_pos_iff.mpr h
    have u : ‖y‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_cmag, inv_mul_cancel₀ hx.ne']
    have t : ‖F y‖ ≤ 1 := agree y u ▸ hb y u
    rwa [map_smul, norm_smul, norm_inv, norm_cmag, inv_mul_le_iff₀ hx, mul_comm] at t
  refine ⟨F.mkContinuous 1 bound, ?_, F.mkContinuous_norm_le zero_le_one bound, agree⟩
  have hm : NearlyInternal m := ni_cmag.add (NearlyInternalOn.const _)
  exact hm.smul (hn.comp ((hm.inv fun x _ => hp x).smul NearlyInternalOn.id) fun x _ => un x)

end

section

wvariable Narrow

private abbrev inputs (i) := (panel i).U

private theorem count :
    (fun i => (Fintype.card (inputs i) : ℝ)) ≼ scalePower (Expo.visc * 0.00001) :=
  Narrow.u.congr (holds_of_all fun _ => by rw [Fintype.card_fin])

private theorem poly : PolyCard inputs := ⟨_, count⟩

private theorem offset {a b : (ControllerOperation.Meter panel).X}
    (h : ‖a - b‖ ≤ Real.exp (-0.1 * Budget.vp 936))
    {u : Act.X} (hu : ‖u‖ ≤ 1) :
    ‖cmat a u - cmat b u‖ ≤ Real.exp (-0.09 * Budget.vp 936) := by
  rw [← sub_apply, ← map_sub]
  have hcm : ‖cmat (a - b)‖ ≤ Real.exp (Expo.visc * 0.00001) * Real.exp (-0.1 * Budget.vp 936) :=
    cmat.le_of_opNorm_le_of_le
      ((cmat_desc poly).norm.trans (poly.rep.norm_le_exp_iff.mpr count)) h
  refine (ContinuousLinearMap.le_of_opNorm_le_of_le _ hcm hu).trans ?_
  rw [mul_one, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hz : 0 ≤ Expo.visc := zero_le_one.trans (Budget.one_le_B _)
  have hv : Expo.visc ≤ Budget.vp 936 :=
    le_mul_of_one_le_right hz (Budget.one_le_B _)
  linarith only [hv, hz]

end

public theorem target : WStep (TriggerLaw Narrow) (Target : MeterLaw) := by
  filter_upwards
  intros
  obtain ⟨F, ni, h, eq⟩ := extend TriggerLaw.ni TriggerLaw.unit TriggerLaw.linear
  obtain ⟨g, hg, hg'⟩ := exists_cmat poly F ni
  rw [← hg] at eq
  let t : Target := ⟨g⟩
  refine ⟨t, hg'.trans h, eq, ?_⟩
  intro a ha u hu
  rw [← eq u hu]
  exact offset ha hu

end StableCascade.DeletionComparison

end OAI.MathematicalPhysics.NavierStokes
