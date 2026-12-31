module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.ChargingGeometryRay
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingDial
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Tempo
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-! # The time band in the charging problem -/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set
variable [Scale]

namespace LayerCharging
open ChargingGeometry

variable [Params] [FarApart]

theorem hours_band : TimeBand hours.dom where
  isOpen := hours.isOpen_dom
  connected := hours.ordConnected
  core :=
    (Icc_subset_Icc (by rw [hours_lo]; norm_num [entry]) hours_core).trans hours.Icc_dom
  subset := by
    intro x hx
    refine ⟨?_, sub_pos.mp (one_sub_pos hx)⟩
    obtain ⟨y, ⟨yl, -⟩, hn⟩ := hx
    change ‖x - y‖ ≤ scalePowerNorm (-10) at hn
    rw [hours_lo] at yl
    have h : y - x < budget := by
      refine col_lt budget_pos.le ?_
      rw [norm_sub_rev, norm_budget]
      exact hn.trans_lt (by trop [])
    exact (sub_le_sub yl le_rfl).trans_lt (sub_lt_comm.mp h)

end LayerCharging
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
