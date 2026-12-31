module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw

/-!
# Additional BL facts

Also records a useful bound for raw solver outputs versus Schwarzschild.

`normalised` makes it easy to gain AF decay through derivatives: use the
coordinates z and x with z almost zero and srad x near 1, applying it to
the metric evaluated at the dilated point (values in fixed Cartesian
components, not dilated).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix

namespace Kerr

open Ax Ext.EE.Spot
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

class BLExtraTheory : Prop where
  D_dr {x : V 4} (_h : 0 < srad x) (i j : Fin 4) :
    Cal.D i (fun y => dr y j) x =
      (srad x)⁻¹ * (1 - square dt - square (dr x)) i j
  christ_zero {x : V 4} (_h : 2 < srad x) (k : Fin 4) :
    Matrix.of (christ (bl 0) x k) =
      let r := srad x
      let f := 1 - 2 / r
      let n := dr x
      (dt k / (r^2 * f)) • (Matrix.vecMulVec dt n + Matrix.vecMulVec n dt)
        + (n k / r^2) • (f • square dt - f⁻¹ • square n +
            (2:ℝ) • (1 - square dt - square n))
  christ_zero_tt {x : V 4} (_h : 2 < srad x) (i : Fin 4) :
    christ (bl 0) x i 0 0 =
      ((1 - 2 / srad x) / srad x ^ 2) * dr x i
  inv_bl_zero {x : V 4} (_h : 2 < srad x) :
    (bl 0 x)⁻¹ =
      eta 4 - (2 / srad x) • square (dr x) - (2 / (srad x - 2)) • square dt
  normalised :
    ∃ f : ℝ × ℝ × V 4 → Mat 4 4,
      ∀ a z x, |a| < 1 → 2 * |z| < srad x →
        ContDiffAt ℝ ω f (a, z, x) ∧
        (0 < z → bl a (z⁻¹ • x) = eta 4 + z • f (a, z, x))

export BLExtraTheory (D_dr christ_zero christ_zero_tt inv_bl_zero normalised)
end Kerr

namespace Ext.Ell
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

@[expose] def SchwClose [Respond] (h : ℝ) : Prop :=
  ∀ a Λ S H, Safe h a Λ S H →
    X 0.01 h (h ^ (0.008 : ℝ)) (cr h a Λ S H - Kerr.bl 0)

class SchwCloseTheory : Prop where
  close : ∀ᶠ h in 𝓝[>] 0, ∀ [Respond], RawOK h → SchwClose h

end Ext.Ell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
