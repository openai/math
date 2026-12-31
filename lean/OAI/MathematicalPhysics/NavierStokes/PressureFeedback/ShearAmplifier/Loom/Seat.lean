module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Recipe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Arena
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Margins at launch

Two margins needed at the interface with actual launch geometry:
the vertical timing allowance through hearing, and the spatial buffer
through phase gating.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open Cadence
open BufferedCylinder (Day Hall)

/-!
## Timing through Marker focus interpolation
-/

section
variable [Scale]

variable [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Act] [Encore] [FinalInsertion.Marker]

/-- Ample room around the marker focus and short duration of hearing. -/
class MarkerTiming : Prop where
  pre (z) : t1.gate nodeB ≤ FinalInsertion.Marker.focus z - 4 * Terminal.window
  post (z) : FinalInsertion.Marker.focus z + 4 * Terminal.window ≤ PressureLaw.finish
  short : PressureLaw.finish - t1.gate nodeB ≤ 10000
end

/-!
## Leases in the static room

Angular and label steps issued by the K banner are within
the sharp geometry neighborhood.
-/

open Sharp PortEnvironment

variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
  [Encore] [Material.Farm] [LaunchLabels.Address]
variable [HarmonicTransfer.FarApart] [GridOK]
variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Location]

lemma dirs_close {x y : Stop} (h : y - x ∈ (FinalInsertion.flag false).dirs) : Close x y := by
  change ‖(FinalInsertion.Room.dxStatic * (y.1 - x.1),
    FinalInsertion.Room.world.da * (y.2 - x.2))‖ ≤ 1 at h
  rw [FinalInsertion.Location.dxStatic, Prod.norm_def, max_le_iff] at h
  have low : cap 810.1 ≤ Era.wind :=
    (by tfast : cap 810.1 ≤ (cap 811) ^ 2).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le GridOK.v.lo _)
  have pos : 0 < FinalInsertion.width := Real.exp_pos _
  have up : FinalInsertion.width⁻¹ ≤ kp (-0.979) := by tfast
  obtain ⟨hx, hz⟩ := (StressInverse.cap_le pos (le_trans (by tfast) low)).mp h.1
  rw [norm_asymptoticVector3, max_le_iff] at hx
  refine ⟨hx.1.trans up, hz.trans (inv_anti₀ (Real.exp_pos _) low), fun i hi => ?_⟩
  have ht := (norm_le_pi_norm _ i).trans h.2
  change ‖FinalInsertion.Room.world.da i * (y.2 i - x.2 i)‖ ≤ 1 at ht
  simp only [norm_mul, FinalInsertion.Location.da, ite_eq_right hi.not_ge, Geo.norm_rod pos] at ht
  refine le_trans ?_ up
  rwa [← one_div, le_div_iff₀' pos]

lemma lease_close {x y : Stop} (h : Apt.Lease x y) : Close x y :=
  dirs_close h.le

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
