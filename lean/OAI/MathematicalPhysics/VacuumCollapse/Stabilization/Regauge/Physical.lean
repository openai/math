module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge

open Stabilization

/-! # Vacuum and the Euler-Lagrange tensor -/

set_option autoImplicit false

public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {q : Ground (Ten ℝ)} {z : V 4}

theorem physical_mat : physical q = fun y => mat (gland .e q y) :=
  funext fun y => by
    have h : seam .e y = 2 * y 0 := by
      change 2 * (1 * y 0) = _
      rw [one_mul]
    rw [mat_gland, h]
    rfl

theorem weft_ricci [GeometryAPI] (hc : ContDiffAt ℝ 2 q.uncurry z)
    (hg : Reduced.Good (q.uncurry z)) :
    weft .e q z = 0 ↔ Coord.ricci (physical q) z = 0 := by
  rw [weft, GeometryAPI.ein_zero (gland_cd _ hc) (gland_det _ hg), zero_smul, physical_mat]

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge
