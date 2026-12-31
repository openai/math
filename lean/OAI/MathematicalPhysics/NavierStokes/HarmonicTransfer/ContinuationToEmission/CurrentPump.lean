module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotentialDefinition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction

/-!
# The current compensation in kinematics

Paper II. Starting from the outer interface,
take off `N` from the area and in parallel add `current N J` to the
vacuum flux potential in constructing inner-wall data (before incident
adjustments). Here `N` is total density in the layer, `J` total axial
current. The key point is that the reduced correction (i.e. the correction
at the level of actual flux)
is exactly the kinematically required one modulo continuity on angular
means; see `red_current`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ContinuationToEmission
open Analysis.AsymptoticField ExteriorPotential Packet
open scoped FastPack

variable [Scale] {τ : Tile 𝓡}

/-- Primitive of `-(∂t+U∂z)N`, via continuity on angular means.
Here `J` uses full axial velocity (in the cylinder frame). -/
def current (N J : Sheet τ) : Sheet τ :=
  gz (mean (J - U • N)) - pane (dt N + U • dz N)

open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub

theorem current_add (N N' J J' : Sheet τ) :
    current (N + N') (J + J') = current N J + current N' J' := by
  simp only [current, c_add, smul_add, add_sub_add_comm,
    add_add_add_comm (pane (dt N)) (pane (dt N'))]

theorem current_sub (N N' J J' : Sheet τ) :
    current (N - N') (J - J') = current N J - current N' J' := by
  apply eq_sub_of_add_eq
  simp only [← current_add, sub_add_cancel]

theorem disc_current {N J : 𝓡 → Sheet τ} (dN : Disc N) (dJ : Disc J) :
    Disc (fun z => current (N z) (J z)) := by
  have drift {f : 𝓡 → Sheet τ} (d : Disc f) : Disc (fun z => U • f z) :=
    (Disc.const U).smul d
  exact (((dJ.sub (drift dN)).cmap mean).cmap gz).sub
    (((dN.cmap dt).add (drift (dN.cmap dz))).cmap pane)

/-- Kinematic residual, in terms of the laboratory axial current
`J - U • N` and time derivative `dt + U • dz`. -/
theorem red_current_lab (N J : Sheet τ) :
    red (current N J) + (dt N + U • dz N) =
      mean ((dt N + U • dz N) + dz (J - U • N)) := by
  have z (f : Sheet τ) : red (pane f) = pane f := (red_part ..).trans (pane_red f)
  have k (f g : Sheet τ) : mean g - pane f + f = mean (f + g) := by
    rw [add_comm, ← add_sub_assoc, add_sub_right_comm,
      ← eq_sub_iff_add_eq.mpr (mean_add_pane f), c_add]
  simp only [current, c_sub red, red_gz, z, dz, pd_mean, k]

theorem red_current (N J : Sheet τ) :
    red (current N J) + (dt N + U • dz N) = mean (dt N + dz J) := by
  simp only [red_current_lab, c_sub, ContinuousLinearMap.map_smul_of_tower,
    add_assoc, add_sub_cancel]

end HarmonicTransfer.ContinuationToEmission

end

end OAI.MathematicalPhysics.NavierStokes
