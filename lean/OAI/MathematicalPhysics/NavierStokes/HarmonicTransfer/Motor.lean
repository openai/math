module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Transit
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Timing
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Platform
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.GeometricInputsToInteriorEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.SealMasksAndLocalEstimates
public import OAI.Analysis.AsymptoticField.Trajectory.Mapper
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastCol

namespace Bore

variable [Scale]

/-- Dry velocity in the receiving frame (slow time and aperture coordinates). -/
class DryFlow where
  dry : Flow
  drift : 𝓡 → 𝓡

variable [DryFlow]

open DryFlow

open ElasticDrive in
/-- The particular flux used for the reference column. -/
class DryFormula [ExRad] [Platform] [Reference] [Vacuum] : Prop where
  eq : DryFlow.dry = raw (ExteriorPotential.cvt .inner origin.iY origin.iF)

class DryLaw [Params] [Cap.Modulation] [Cap.Ornament] : Prop where
  sheltered :
    Sheltered (2 * Ex.cap) dry
      (cap Cap.Ornament.crown) (averaged Cap.Ornament.crown)
      drift (Icc (-1) 0)

class DryLocal : Prop where
  harm {s x} : (s, x) ∈ region → clap univ (fun y => dry (s, y)) x = 0
  jet {s x} : (s, x) ∈ region →
    JetBound {h | ‖h‖ ≤ PhysicalExtension.depth} (fun y => dry (s, y)) x (Real.exp 4)

end Bore

namespace Guard

open Bore Keel Transfer

section
variable [Scale]

/-- Slot room protection criterion, based just on A11 comparison. -/
class BoreCard [Params] [Keel] : Prop where
  room {a b : 𝓡} {x : CCurve AsymptoticVector3} :
    a ≤ b → Icc a b ⊆ life → x.Tracks (Icc a b) 0 v →
    (∀ t ∈ Icc a b, x t ∈ arena) →
    (‖rf‖ ^ 2 < ‖area (Rc⁻¹ • x a)‖ ∨ Bore.je 1.5 ≤ ‖(Rc⁻¹ • x a) 2‖) →
    area (Rc⁻¹ • x a) ≤ 1 / 8 → ‖(Rc⁻¹ • x a) 2‖ ≤ Bore.je 2 →
    x.Calm (Icc a b) 0 v Bore.growth ∧
    ∀ t ∈ Icc a b, Bore.Cleared rf (Rc⁻¹ • x t)

/-! ## Comparison dates -/

theorem slow_life : life ⊆ slow := by
  have absT : |emissionTimescale| ≤ emissionTimescale := (abs_of_nonneg (cpowN_pos _).le).le
  have start : emissionTimescale * (-1) ∈ timeTile.dom :=
    Time.abs_le_mem (by rw [mul_neg_one, abs_neg]; exact absT)
  have stop : emissionTimescale * Slot.last ∈ timeTile.dom := by
    apply Time.shift (Time.abs_le_mem absT)
    rw [← mul_sub_one, norm_mul, Slot.norm_last_sub_one]
    tfast
  intro s hs
  exact Time.ordConnected.out start stop
    ⟨mul_le_mul_of_nonneg_left hs.1 (cpowN_pos _).le,
     mul_le_mul_of_nonneg_left hs.2 (cpowN_pos _).le⟩

theorem entryDates : dStart ≤ ChargingGeometry.entry := by norm_num [dStart, ChargingGeometry.entry]

end

variable [Scale] [Params]

/-- Through acceleration (including quiet). -/
abbrev driveTime := Icc (-1) (1 - Slot.t0)

abbrev accelTime := Icc ChargingGeometry.entry (1 - Slot.t0)

theorem driveLife : driveTime ⊆ life :=
  Icc_subset_Icc le_rfl ((sub_le_self _ Slot.t0_pos.le).trans Slot.one_lt_last.le)

theorem accelDrive : accelTime ⊆ driveTime :=
  Icc_subset_Icc (neg_one_lt_dStart.le.trans entryDates) le_rfl

theorem accelLife : accelTime ⊆ life := accelDrive.trans driveLife

theorem accelDates [FarApart] : ChargingGeometry.entry ≤ 1 - Slot.t0 :=
  ChamberSolution.entry_seam.le

/-! ## Plate-column comparisons -/

theorem arena_region {s x} (hs : s ∈ life) (hx : x ∈ arena) :
    (s, Rc⁻¹ • x) ∈ region :=
  ⟨slow_life hs, .inl (area_nonneg _), .inl (hx.1.trans (sub_le_self _ (by positivity)))⟩

/-- Reference column, slot units. -/
def column [DryFlow] (s : 𝓡) (x : AsymptoticVector3) := Rc • DryFlow.dry (s, Rc⁻¹ • x)

section
variable [Capacity] [Slot.Stress] [Event] [DryFlow]

class PlateApprox : Prop where
  jet : ∀ s ∈ life, ∀ x ∈ arena,
    JetBound (Metric.closedBall 0 (Real.exp (-1))) (plate s - column s) x (Real.exp (-7))
  center : ∀ s ∈ life, JetBound (Metric.closedBall 0 ‖Rc‖) (plate s - column s) 0 (Real.exp (-7))

end

abbrev powerM := 2 * Ex.cap
abbrev nest := ‖Rc‖ * ‖rb powerM‖

abbrev dust := Real.exp (-5)

section
variable [Keel] [DryFlow] [Film]

class Plaza : Prop where
  bare {s x} : s ∈ life → x ∈ arena → (s ≤ dStart ∨ ‖dRad‖ ≤ ‖x‖) →
    VGap v column dust s x
  vacuum {s x} : s ∈ accelTime → x ∈ arena → x ∉ Film.atTime s →
    VGap v column dust s x

end

/-! ## Motion in the column -/

variable [Capacity] [Event]

abbrev unitDisk := Metric.closedBall (0 : AsymptoticVector3) ‖Rc‖

open MovingLoop in
/-- The regular command: price, coda in acceleration, postmaps. -/
class Repertoire [Score] [MovingLoop.Track] : Prop where
  reg : ∀ s, Regular (regular s)
  zero {s} : s ≤ 0 → regular s = 0
  jet : ∀ s ∈ driveTime, ∀ x ∈ unitDisk, JetBound unitDisk (regular s) x (je 0.0001)
  coda : ∀ s ∈ accelTime, regular s = VJet.ceval (Meridian.zjet (tone s))
  before : Glide regular (Icc (-1) sStart) 0
  minus : Glide regular sSpan ‖sRad‖
  after : Glide regular (Icc sEnd (1 - Slot.t0)) 0

/-- Growth control (log through arena, tame and confining in acceleration
for starts in a cone). -/
class ColumnLaw [DryFlow] [Aim] : Prop where
  log {I : Set 𝓡} {r : ℝ} : Glide regular I r → (r = 0 ∨ 1 ≤ r) →
    LogZone column (driveTime ∩ I) (fun _ x => x ∈ arena ∧ r ≤ ‖x‖) dust (logCost 166)
  capture (x : CCurve AsymptoticVector3) :
    x.Tracks accelTime dust column →
    Aim.cone (x ChargingGeometry.entry) →
    (∀ t ∈ accelTime, ‖x t‖ ≤ smallRad) ∧
    x.Calm accelTime dust column (large 270)

/-! ## Approximation on the inner ball -/

variable [Cap.Modulation] [Cap.Ornament]

def slotField (v : Flow) : Wind :=
  fun s x => Rc • v (s, Rc⁻¹ • x)

def crank := regular + slotField (cap Cap.Ornament.crown)

def kick := slotField (averaged Cap.Ornament.crown)

def motor := regular + kick

abbrev slack := je (-0.009)

/-- Averaging lens from the cap umbrella. -/
structure Loupe where
  g : Wind
  reg : ∃ U, IsOpen U ∧ RegularOn (Function.uncurry g) U ∧
    ∀ s ∈ driveTime, ∀ x, ‖x‖ ≤ nest → (s, x) ∈ U
  near : ∀ s ∈ driveTime, ∀ x, ‖x‖ ≤ nest → ‖g s x - x‖ ≤ je (-0.5)
  jac : ∀ s ∈ driveTime, ∀ x, ‖x‖ ≤ nest → Push.Jacobian g s x 1
  error : ∀ s ∈ driveTime, ∀ x, ‖x‖ ≤ nest → Push.Error g crank motor s x slack

/-- Match used only on the inner ball for drive times. -/
class Ignition [DryFlow] : Prop where
  start : ∀ s ∈ driveTime, ∀ x, ‖x‖ ≤ nest → VGap column crank slack s x
  loupe : Nonempty Loupe

end Guard
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
