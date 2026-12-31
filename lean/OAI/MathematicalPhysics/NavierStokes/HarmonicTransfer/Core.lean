module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# The frozen reference meridian (Paper II A14.4)

Used for the flight on the closed layer (from the quiet-time overlap onwards).
Terminal units throughout. We allow a straight oblique transversal `nu`, rather
than requiring the normal; in particular we can keep the transversal of A6,
which in the neck moves *radially* at fixed axial coordinate.

The independent variable is normalized arclength; period `per`. The constant
metric factor `c` is close to one. Quantities are periodic except as noted
(for example, axial inversion is only local in the neck).
The rail is shared: it does not change with program variations.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set

variable [Scale]

class EmissionCurve where
  /-- Distance to the axis. -/
  r : 𝓡 → 𝓡
  /-- Axial coordinate in the lab frame. -/
  z : 𝓡 → 𝓡
  nr : 𝓡 → 𝓡
  nz : 𝓡 → 𝓡
  per : 𝓡
  c : 𝓡

namespace EmissionCurve

variable [EmissionCurve]

/-- Reference meridian. -/
def pos (x : 𝓡) : 𝓡 × 𝓡 := (r x, z x)

/-- Transversal, pointing towards the "outer" side. -/
def nu (x : 𝓡) : 𝓡 × 𝓡 := (nr x, nz x)

/-- Outward area factor: oriented determinant of transversal and tangent. -/
def g (x : 𝓡) : 𝓡 :=
  nr x * dirDerivWithin univ 1 z x - nz x * dirDerivWithin univ 1 r x

/-- Symbol length; same norm as the period. -/
abbrev span [Params] : ℝ := ‖Slot.rStar‖⁻¹

variable [Params]

def cap : Set 𝓡 := {d | ‖d‖ ≤ span}

/-- Axial extent of small-change region in the neck. -/
abbrev neck : ℝ := scalePowerNorm 0.16

class Props : Prop where
  per_pos : 0 < per
  norm_per : ‖per‖ = span
  periodic_r : Function.Periodic r per
  periodic_z : Function.Periodic z per
  periodic_nr : Function.Periodic nr per
  periodic_nz : Function.Periodic nz per
  regular_r : Regular r
  regular_z : Regular z
  regular_nr : Regular nr
  regular_nz : Regular nz
  r_pos (x) : 0 < r x
  one_le_r (x) : 1 ≤ ‖r x‖
  r_le (x) : ‖r x‖ ≤ span
  jet_r (x) : JetBound cap r x ‖r x‖
  jet_z (x) : JetBound cap z x span
  jet_ddz (x) : JetBound cap (dirDerivWithin univ 1 (dirDerivWithin univ 1 z)) x (‖r x‖ / span ^ 2)
  jet_nr (x) : JetBound cap nr x 1
  jet_nz (x) : JetBound cap nz x 1
  g_pos (x) : 0 < g x
  norm_g (x) : ‖g x‖ = 1
  c_small : ‖c - 1‖ ≤ scalePowerNorm (-0.84)
  arclength (x) : dirDerivWithin univ 1 r x ^ 2 + dirDerivWithin univ 1 z x ^ 2 = c ^ 2
  chord (x) {s} : |s| ≤ per / 2 → ‖pos (x + s) - pos x‖ = ‖s‖
  z_zero : z 0 = 0
  neck_nr {x} : ‖x‖ ≤ neck → nr x = 1
  neck_nz {x} : ‖x‖ ≤ neck → nz x = 0
  neck_r {x} : ‖x‖ ≤ neck →
    JetBound {d | ‖d‖ ≤ neck} (fun w => r w - 1) x (scalePowerNorm (-0.65))
  neck_z {x} : ‖x‖ ≤ neck →
    JetBound {d | ‖d‖ ≤ neck} (fun w => z w - w) x (scalePowerNorm (-0.65))

export Props (per_pos norm_per periodic_r periodic_z periodic_nr periodic_nz
  regular_r regular_z regular_nr regular_nz r_pos one_le_r r_le jet_r jet_z jet_ddz jet_nr jet_nz
  g_pos norm_g c_small arclength chord z_zero neck_nr neck_nz neck_r neck_z)

omit [EmissionCurve] in
theorem span_pos' : 0 < span := inv_pos.mpr (norm_pos_iff.mpr Slot.rStar_pos.ne')

variable [Props]

theorem one_le_span : 1 ≤ span :=
  (one_le_r 0).trans (r_le 0)

theorem speed_norm : ‖c‖ = 1 := by
  refine (um_eq_of_near ?_).trans (norm_one (α := 𝓡))
  rw [norm_one]
  exact c_small.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num [Ex.N]))

theorem c_ne : c ≠ 0 := norm_ne_zero_iff.mp (speed_norm ▸ one_ne_zero)

end HarmonicTransfer.EmissionCurve

end

end OAI.MathematicalPhysics.NavierStokes
