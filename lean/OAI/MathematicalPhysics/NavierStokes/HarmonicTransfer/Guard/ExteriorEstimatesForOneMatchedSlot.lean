module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.SealMasksAndLocalEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Basic


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Guard

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale] [p : Params]

open Keel BufferedCylinder.Day

/-- Single-slot exterior estimates for later applications.
Unlike the inverse-map diagnostic these are needed only at fully
matched parameters. -/
class Shoal [Keel] [BufferedCylinder.Day] [Patch] [r : Rooms] : Prop where
  parking : park ∈ Icc TwoRegionControl.tBack switchTime

  room : Seal v life r.q
  minus_seal : Seal v sSpan minus
  pocket : Seal v eSpan r.e
  main : Seal v dSpan r.d

  room_start (x) : r.q (-1) x = oval (Rc⁻¹ • x)
  inscribed {t x} : t ∈ life → ‖x‖ ≤ ‖rf * Rc‖ → r.q t x = 1
  contained {t x} : t ∈ life → 0 < r.q t x → x ∈ arena

  minus_small {t x} : t ∈ sSpan → 0 < minus t x → ‖x‖ ≤ smallRad
  pocket_patch {x} : 0 < r.e TwoRegionControl.tBack x → Patch.allowed x
  seam {t} : t ∈ Icc switchTime Slot.last →
    ∀ x, r.e t x = r.q (Slot.psi t) (inside t x)
  pocket_clear {t x} : t ∈ Icc switchTime Slot.last → r.e t x < 1 → SeePole t x
  pocket_small {t x} : t ∈ eSpan → 0 < r.e t x → ‖x‖ ≤ smallRad

  parked {t} : t ∈ Icc dStart park → ∀ x, r.d t x = roundMask dRad x
  main_small {t x} : t ∈ dSpan → 0 < r.d t x → ‖x‖ ≤ smallRad

  separation {t x} : t ∈ eSpan → 0 < r.d t x → ‖r.e t x‖ < 1
  main_transport {a b x} : a ≤ b → Icc a b ⊆ Icc park Slot.last →
    CTraj v x (Icc a b) → r.d b (x b) = r.d a (x a)

  main_tame : TameZone v dSpan (fun t x => r.d t x ∈ Ioo 0 1) toll tame
  main_inner : TameZone v (Icc park Slot.last) (fun t x => 0 < r.d t x) toll tame

  post_log : LogZone v (Icc park 1) (fun _ x => x ∈ arena) toll logBudget
  late_log : LogZone v (Icc 1 Slot.last)
    (fun t x => x ∈ arena ∧ r.e t x < 1) toll logBudget

/-! ## Stage inputs: motion away from enclosures -/

section Segments

variable [Keel] [BufferedCylinder.Day]
open Aim Film

/-- Price through early stages, and through packing away from the workspace. -/
class EarlyLog : Prop where
  early : LogZone v (Icc (-1) sStart) (fun _ x => x ∈ arena) toll logBudget
  minus : LogZone v sSpan (fun _ x => x ∈ arena ∧ ‖sRad‖ ≤ ‖x‖) toll logBudget
  depart : LogZone v (Icc sEnd dStart) (fun _ x => x ∈ arena) toll logBudget
  main : LogZone v (Icc dStart park) (fun _ x => x ∈ arena ∧ ‖dRad‖ ≤ ‖x‖) toll logBudget
  packing : LogZone v (Icc park ChargingGeometry.entry)
    (fun _ x => x ∈ arena ∧ workRad < ‖x‖) toll logBudget

/-- Price and capture across acceleration through its quiet stage.
Only applies away from the film. -/
class Accelerate [Film] [Aim] : Prop where
  price : LogZone v (Icc ChargingGeometry.entry (1 - Slot.t0)) (fun t x => x ∈ arena ∧ x ∉ atTime t)
    toll logBudget
  capture {x : CCurve AsymptoticVector3} :
    x.Tracks (Icc ChargingGeometry.entry (1 - Slot.t0)) toll v →
    (∀ t ∈ Icc ChargingGeometry.entry (1 - Slot.t0), x t ∈ arena ∧ x t ∉ atTime t) →
      cone (x ChargingGeometry.entry) →
    (∀ t ∈ Icc ChargingGeometry.entry (1 - Slot.t0), ‖x t‖ ≤ smallRad) ∧
    x.Calm (Icc ChargingGeometry.entry (1 - Slot.t0)) toll v (large 270)

/-- Late emission away from the film. -/
class Drift [Film] : Prop where
  passage {a b : 𝓡} {x : CCurve AsymptoticVector3} : a ≤ b → Icc a b ⊆ Icc (1 - Slot.t0) Slot.last →
    x.Tracks (Icc a b) toll v →
    (∀ t ∈ Icc a b, x t ∈ arena ∧ x t ∉ atTime t ∧ (switchTime < t → SeePole t (x t))) →
    (∀ t ∈ Icc a b, ‖x t - x a‖ < 1) ∧ x.Calm (Icc a b) toll v (large 270)

end Segments

/-! ## Inputs traced by stable references -/

section

/-- A reference trajectory: traced in an auxiliary field (possibly only
defined locally), already stable. Derivative data of `u` is consulted
only along the path. -/
structure Guide (v : Wind) (a b : 𝓡) (u : Wind) (x : 𝓡 → AsymptoticVector3) : Prop where
  traj : CTraj u x (Icc a b)
  stable : LinStable (clin u x) a b (large 270)
  reverse : LinStable (clin u x) b a (large 270)
  gap : ∀ t ∈ Icc a b, VGap u v (micro 282) t (x t)

variable [Keel]
open Aim Film Patch

/-- Use ambient control in the workspace across all packing stages. -/
class Work [BufferedCylinder.Day] [Aim] : Prop where
  through {t y} : t ∈ Icc park ChargingGeometry.entry → ‖y‖ ≤ workRad →
    ∃ u x, Guide v park ChargingGeometry.entry u x ∧ x t = y ∧
      (t = park → ‖y‖ ≤ ‖dRad‖ →
        (∀ s ∈ Icc park ChargingGeometry.entry, ‖x s‖ ≤ smallRad) ∧
        ∀ z : AsymptoticVector3, ‖z - x ChargingGeometry.entry‖ ≤ micro 281 → cone z)

/-- From acceleration onward, hits on the film enable a direct stability argument. -/
class Catch [Film] : Prop where
  through {t y} : t ∈ Icc ChargingGeometry.entry Slot.last → y ∈ atTime t →
    ∃ u x, Guide v ChargingGeometry.entry Slot.last u x ∧ x t = y ∧
      (∀ s ∈ Icc ChargingGeometry.entry Slot.last, ‖x s‖ ≤ smallRad)

/-- Inverse-ellipsoid version of return: starts at the child's room. -/
class Elliptic [Patch] : Prop where
  ending {y} : 0 < oval (Rc⁻¹ • inside switchTime y) →
    ∃ u x, Guide v TwoRegionControl.tBack switchTime u x ∧ x switchTime = y ∧
      (∀ s ∈ Icc TwoRegionControl.tBack switchTime, ‖x s‖ ≤ smallRad) ∧
      ∀ z : AsymptoticVector3, ‖z - x TwoRegionControl.tBack‖ ≤ micro 281 → allowed z ∧ ‖dRad‖ < ‖z‖

end

/-! ## Stationary collar inputs -/

/-- Protection certificate on a sharp radius: approximate conservation
of ordinary Euclidean radius along every admissible path staying there;
tameness budget `M` on such segments. -/
def Collar (u : Wind) (I : Set 𝓡) (R M : ℝ) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → Icc a b ⊆ I → ∀ ⦃x : CCurve AsymptoticVector3⦄,
    x.Tracks (Icc a b) toll u → (∀ t ∈ Icc a b, ‖x t‖ = R) →
    ‖clen (x b) - clen (x a)‖ < R ∧ x.Calm (Icc a b) toll u M

class MinusCollar [Keel] : Prop where
  ok : Collar v sSpan ‖sRad‖ (large 270)

class MainCollar [Keel] [BufferedCylinder.Day] : Prop where
  ok : Collar v (Icc dStart park) ‖dRad‖ (large 270)

class Parking [BufferedCylinder.Day] : Prop where
  time : park ∈ Icc TwoRegionControl.tBack ChargingGeometry.entry

/-- Set on which we compare to a tethered field (see `Bands`). -/
abbrev ringZone (I : Set 𝓡) (R : ℝ) : Set (𝓡 × AsymptoticVector3) :=
  I ×ˢ {x | ‖x‖ = R}

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
