module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Motor
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.CoreScaleGeometry


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Guard.Late
open Analysis.AsymptoticField Set
open scoped FastPack

/-! ## Late estimates -/

section Frames

open Slot

variable [Scale] [Params]

/-- Slot laboratory units. -/
abbrev Body := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Core extent used in the late vacuum estimate (valuation norm). -/
abbrev edge := scalePowerNorm 0.099

/-- Natural small length scale for gradients. -/
def cap : Set AsymptoticVector3 := {z | ‖z‖ ≤ Real.exp (-0.21)}

/-- Wider range in deep bore. -/
def width (x : AsymptoticVector3) : Set AsymptoticVector3 := {z | z ∈ cap ∨ ‖z‖ ≤ 1 ∧ area x ≤ 1/4}

/-- Points with wide film clearance. Used e.g. for return and plate. -/
def heart : Set AsymptoticVector3 := {x | area x < 1 / 2 - kd⁻¹ ^ 2 / 1000 ∧ ‖x‖ ≤ edge}

/-- Long through pre-emission, terminal times. -/
def old := Icc (term (1 - t0)) Time.start

/-- Emission begins (receiving time). -/
abbrev beginEmit := Time.start / emissionTimescale

/-- Emission, receiving times. -/
def now := Icc beginEmit Slot.last

/-- Aperture position in slot coordinates (receiving time). -/
def put (s : 𝓡) (x : AsymptoticVector3) := center (phi s) + rStar • x

/-- Velocity in terminal units. -/
def localLab (b : Body) (t : 𝓡) (x : AsymptoticVector3) :=
  vStar⁻¹ • b (slot t) (rStar • x)

/-- Lab velocity in aperture lengths per receiving time, at a point in the moving frame. -/
def payload (b : Body) (s : 𝓡) (x : AsymptoticVector3) :=
  (emissionTimescale / vStar) • b (phi s) (put s x)

/-- Boosted velocity in the same coordinates as `payload`. -/
def wind (b : Body) (s : 𝓡) (x : AsymptoticVector3) :=
  (emissionTimescale / vStar) • (b (phi s) (put s x) + boost)

/-- The dry cylinder comparison on the core. -/
structure Clear (b : Body) (dry : Bore.Flow) : Prop where
  pre {t x} : t ∈ old → x ∈ heart →
    JetBound (width x) (localLab b t) x (Real.exp (-0.22) / ‖t‖)
  emission {s x} : s ∈ now → x ∈ heart →
    JetBound (width x) (fun y => wind b s y - dry (s, y)) x (Real.exp (-9))

/-- Estimates off a closed film. There is a test for which branch
of the emitting vacuum is active. -/
structure Sound (b : Body) (film : 𝓡 → Set AsymptoticVector3) (dry : Bore.Flow) : Prop where
  long {t x} : t ∈ old → rStar • x ∉ film (slot t) →
    JetBound cap (localLab b t) x (Real.exp (-0.22) / ‖t‖)
  /-- During emission. The signed test is nearly internal on central vacuum;
  it's strictly positive outside the center (still in vacuum).
  Negative side: dry comparison. Positive side: exterior estimate. -/
  echo : ∃ f : 𝓡 × AsymptoticVector3 → 𝓡,
    NearlyInternalOn f {p | p.1 ∈ now ∧ ‖p.2‖ ≤ edge ∧ put p.1 p.2 ∉ film (phi p.1)} ∧
    ∀ s ∈ now, ∀ x : AsymptoticVector3, put s x ∉ film (phi s) →
      f (s, x) ≠ 0 ∧
      (f (s, x) < 0 → ‖x‖ ≤ edge ∧ x ∈ Bore.bore ∧
        JetBound cap (fun y => wind b s y - dry (s, y)) x (Real.exp (-9))) ∧
      (0 ≤ f (s, x) → JetBound cap (payload b s) x (Real.exp (-9)))

end Frames

/-!
## Late velocity in the archived layer

Vacuum estimates transferred from the constituent solves and off-rail
velocity recipe. Also with the first stress variation (on the core).
-/

section Speed

open ChamberSolution ThroughLayer Bore.DryFlow

variable [Scale] [Params] [Capacity] [Annals] [Report] [Bore.DryFlow]

/-- Closed film of the right report, in slot units at the given slot time. -/
def wall (p : Prompt) (σ s : 𝓡) : Set AsymptoticVector3 :=
  let R := (Report.right p).promote
  {x | ((s, σ), x) ∈ R.place '' R.film}

/-- Vacuum speed estimates on the actual archive. -/
class Speeds : Prop where
  /-- Refilled vacuum at outer bank. Terminal coordinates. -/
  bank {p : Prompt} : p.OK → ∀ t ∈ late,
    let R := Report.right p
    ∀ z : AsymptoticVector3, z 2 = R.top →
      JetBound cap (fun x => R.bVac ((t, 0), x))
        (R.Y ((t, 0), z)) (Real.exp (-0.22) / max ‖emissionTimescale‖ ‖t‖)
  sound {p : Prompt} : p.OK →
    Sound (fun s => (Annals.layer p).b (s, 0)) (wall p 0) dry
  /-- No vorticity on the core. -/
  zero {p : Prompt} {s σ x} : p.OK → s ∈ second → σ ∈ disk → Slot.rStar⁻¹ • x ∈ heart →
    Annals.layer p (s, σ) x = 0
  clear [Slot.Stress] {p : Prompt} : p.OK → Clear (Annals.layer p).combined dry
  rig [Slot.Stress] {s x} : s ∈ second → Slot.rStar⁻¹ • x ∈ heart →
    RigOn (fun p => (Annals.layer p).combined s x) promptSet

end Speed

/-!
## Late exterior readings, off the rail

Bound the actual exterior recipe of the archived reel. We only
need **values** at this stage. Everything here is laboratory
coordinates, terminal units, velocity without incident.
-/

section OffRail

open ChamberSolution ThroughLayer Bore.DryFlow

/-- Three estimates, depending on time period and position. -/
inductive Signal
| pre
| exterior
| bore

variable [Scale]

/-- When each estimate is required: before the emitting pulse; or else
the bore comparison through the central, inner side of the coil and a
tiny velocity estimate on the rest. Times here cover the whole request,
including the overlaps and buffers. -/
def Need (t : 𝓡) (inner : Prop) : Signal → Prop
  | .pre => t ≤ Time.start
  | .exterior => Time.start ≤ t ∧ ¬ inner
  | .bore => Time.start ≤ t ∧ inner

/-- To boosted coordinates. -/
def lift (t : 𝓡) (x : AsymptoticVector3) := x + (U * t) • asymptoticUnitVec 2

variable [Bore.DryFlow]

/-- Target velocity. -/
def Signal.model (t : 𝓡) : Signal → (AsymptoticVector3 → AsymptoticVector3)
  | .pre | .exterior => 0
  | .bore => fun x => emissionTimescale⁻¹ • dry
    (t / emissionTimescale, lift t x) - U • asymptoticUnitVec 2

/-- Error tolerance. -/
def Signal.fee (t : 𝓡) : Signal → ℝ
  | .pre => Real.exp (-0.22) / ‖t‖
  | .exterior | .bore => Real.exp (-10)

variable [EmissionCurve]

/-- Classification using fixed rail. -/
def inner (x : AsymptoticVector3) : Prop := ‖x‖ ≤ edge ∧ EmissionCurve.rimGap x < 0

/-- Velocity estimates off the fixed rail. -/
def Faint (t : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ x ∈ ChamberSolution.outside, ∀ i, Need t (inner x) i → ‖f x - i.model t x‖ ≤ i.fee t

variable [Params] [Capacity] [Finale]

/-- Intermediate estimates before harmonic extrapolation to moved banks. -/
class OffRail : Prop where
  faint {p : Prompt} : p.OK → ∀ σ ∈ disk, ∀ t ∈ late,
    Faint t (fun x => ((Finale.reel p σ).vac t x).2)
  rig {t x} : t ∈ late → x ∈ ChamberSolution.outside →
    RigOn (fun p => (Finale.reel p.1 p.2).vac t x) (promptSet ×ˢ loose)

end OffRail

/-! ## Calendar facts for late estimates -/

section Times

open ChamberSolution
open Slot hiding late

variable [Scale]

/-- Time separating old and new estimates, in slot units. -/
abbrev cut := slot Time.start

theorem cut_lt : cut < 1 :=
  slot_lt.mpr (Time.start_neg.trans_eq term_one.symm)

variable {s t : 𝓡}

theorem begin_le : beginEmit ≤ -1 :=
  (div_le_iff₀ emissionTimescale_pos).mpr (by rw [neg_one_mul]; exact early_start.lt_neg.le)

theorem now_term (h : s ∈ now) : Time.start ≤ s * emissionTimescale :=
  (div_le_iff₀ emissionTimescale_pos).mp h.1

theorem slot_mul (s) : slot (s * emissionTimescale) = phi s := by
  rw [← term_phi, slot_term]

theorem now_slot (h : s ∈ now) : phi s ∈ Icc cut last :=
  ⟨slot_le.mpr ((now_term h).trans_eq (term_phi s).symm),
    (phi_mono h.2).trans_eq phi_last⟩

theorem psi_now (h : t ∈ Icc cut last) : psi t ∈ now := by
  refine ⟨(div_le_iff₀ emissionTimescale_pos).mpr ?_, (psi_mono h.2).trans_eq psi_last⟩
  rw [← term_phi, phi_psi]
  exact slot_le.mp h.1

variable [Params]

theorem joint_second : Icc seam last ⊆ second :=
  fun _ h => ⟨after_of_le h.1, le_mem_collar h.2⟩

theorem term_old (h : s ∈ Icc seam cut) : term s ∈ old :=
  ⟨term_mono h.1, term_le.mpr h.2⟩

theorem old_slot (h : t ∈ old) : slot t ∈ Icc seam cut :=
  ⟨term_le.mp h.1, slot_mono h.2⟩

theorem old_late (h : t ∈ old) : t ∈ late :=
  joint_second ⟨(old_slot h).1, (old_slot h).2.trans (cut_lt.trans one_lt_last).le⟩

variable [FarApart]

theorem to_emit (ht : t ∈ late) (hs : Time.start ≤ t) : t ∈ timeTile.dom := by
  have h := Slot.term_lt_twice ht.2
  rw [Slot.term_slot] at h
  exact Time.sub ⟨hs, h.le.trans Time.stop_bound⟩

theorem seam_cut : seam < cut :=
  seam_onset.trans (term_lt.mp start_gt_term_onset)

theorem now_second (h : s ∈ now) : phi s ∈ second :=
  joint_second ⟨seam_cut.le.trans (now_slot h).1, (now_slot h).2⟩

theorem now_late (h : s ∈ now) : s * emissionTimescale ∈ late := by
  rw [← term_phi]
  exact term_late.mpr (now_second h)

theorem now_slow (h : s ∈ now) : s ∈ Bore.slow := by
  change emissionTimescale * s ∈ timeTile.dom
  rw [mul_comm]
  exact to_emit (now_late h) (now_term h)

theorem now_norm (h : s ∈ now) : ‖s‖ ≤ 1 :=
  Bore.slow_norm (now_slow h)

end Times

/-! ## Heart through the frame change -/

section Aperture

open Slot

variable [Scale]

/-- From aperture to laboratory terminal units. -/
def here (s : 𝓡) (x : AsymptoticVector3) := x - (U * (s * emissionTimescale)) • asymptoticUnitVec 2

theorem area_here (s x) : area (here s x) = area x := by
  simp [area, here, asymptoticUnitVec]

theorem width_here (s x) : width (here s x) = width x := by
  rw [width, area_here]
  rfl

theorem cap_zero : 0 ∈ cap := norm_zero.trans_le (Real.exp_pos _).le

theorem cap_width (x) : cap ⊆ width x := fun _ h => .inl h

variable [Params]

theorem put_here (s x) : put s x = rStar • here s x := by
  rw [put, ← slot_mul]
  simpa only [here, Slot.lab, mul_comm _ U] using lab_eq (s * emissionTimescale) x

theorem boost_wind (b s x) :
    wind b s x = payload b s x + emissionTimescale • U •
      (asymptoticUnitVec 2 : AsymptoticVector3) := by
  rw [wind, smul_add, boost_eq, ← mul_smul
    (emissionTimescale / vStar) vStar, div_mul_cancel₀ _ vStar_pos.ne']
  rfl

/-- From aperture to receiving slot lengths: the length factor Rc
times the aperture velocity factor is the receiving slot's velocity factor. -/
theorem velocity_factor : Rc * (emissionTimescale / vStar) = Nscl⁻¹ := by
  rw [vStar_eq, ← mul_div_assoc, mul_comm Nscl, div_mul_eq_div_div,
    div_self (mul_ne_zero Rc_pos.ne' emissionTimescale_pos.ne'), one_div]

theorem div_rate : emissionTimescale / vStar * rStar = (Nscl ^ 2)⁻¹ := by
  rw [mul_comm, rStar, div_mul_eq_mul_div, velocity_factor, div_eq_mul_inv, ← inv_pow, sq]

attribute [local instance] ModelVectorSpace.ultraDist

omit [Params] in
theorem open_heart : IsOpen heart := by
  have hc : Continuous area := continuousOn_univ.mp
    (Asymptotic.RegOn.area RegularOn.id).ni.continuousOn
  exact (isOpen_lt hc continuous_const).inter (um_box_isOpen (by trop []))

variable [FarApart] {s : 𝓡} {x : AsymptoticVector3}

theorem here_close (hs : s ∈ now) (x) : ‖here s x - x‖ ≤ edge := by
  rw [here, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
    norm_asymptoticUnitVec, mul_one]
  trop [now_norm hs]

theorem heart_here (hs : s ∈ now) (hx : x ∈ heart) : here s x ∈ heart := by
  refine ⟨by rw [area_here]; exact hx.1, ?_⟩
  exact um_pass (here_close hs x) hx.2

end Aperture

end HarmonicTransfer.Guard.Late

end

end OAI.MathematicalPhysics.NavierStokes
