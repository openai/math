module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.C2
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Real Weyl bridge and first variation

Relate the field construction to real-coordinate Weyl. This lets us use field
identities directly on derivatives along smooth curves of metric jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot

set_option autoImplicit false

public section

open Cal Filter
open scoped Topology ContDiff FastInstances Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

theorem kul_real (g h : Mat 4 4) : kul g h = kulkarni g h := by
  funext i j k l
  unfold kul kulkarni
  ring

theorem schouten_real {g : V 4 → Mat 4 4} {x}
    (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    schouten g x = Coord.schouten g x := by
  rw [Coord.schouten, ← ricci_real' hg hd, ← scalar_real' hg hd, schouten,
    EE.schouten, half_real, map_inv₀, map_ofNat, smul_sub, smul_smul]
  change (2:ℝ)⁻¹ • ricci g x - (12⁻¹ * scalar g x) • g x = _
  rw [one_div, show 12⁻¹ * scalar g x = 2⁻¹ * (scalar g x / 6) by ring]

theorem weyl_real {g : V 4 → Mat 4 4} {x}
    (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    weyl g x = Coord.weyl g x := by
  rw [Coord.weyl, ← riemann_real' hg hd, ← schouten_real hg hd, ← kul_real]
  rfl

/-! ### Straight lines -/

variable {x : V 4}

private theorem dir_line (a b : Mat 4 4) :
    (DirRep.rel (0 : ℝ) 1).mat_pi 0 (duoM a b) (fun t => a + t • b) := by
  have h : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    exact (ContinuousLinearMap.toSpanSingleton ℝ b).hasFDerivAt.const_add a
  have r := DirRep.relM h.differentiableAt 1
  rw [zero_smul, add_zero, show fderiv ℝ (fun t : ℝ => a + t • b) 0 1 = b from h.deriv] at r
  exact r

private theorem pd_line {a b : V 4 → Mat 4 4} (ha : ContDiffAt ℝ 1 a x)
    (hb : ContDiffAt ℝ 1 b x) (i : Fin 4) (t : ℝ) :
    pd i (a + t • b) x = pd i a x + t • pd i b x := by
  have da := ha.differentiableAt (by decide)
  have db := hb.differentiableAt (by decide)
  unfold pd
  exact DFunLike.congr_fun (da.hasFDerivAt.add (db.hasFDerivAt.const_smul t)).fderiv _

private theorem pp_line {a b : V 4 → Mat 4 4} (ha : ContDiffAt ℝ 2 a x)
    (hb : ContDiffAt ℝ 2 b x) (i j : Fin 4) (t : ℝ) :
    pd i (pd j (a + t • b)) x = pd i (pd j a) x + t • pd i (pd j b) x := by
  have e : pd j (a + t • b) =ᶠ[𝓝 x] pd j a + t • pd j b := by
    filter_upwards [ha.eventually (by decide), hb.eventually (by decide)] with y ha hb
    exact pd_line (ha.of_le (by decide)) (hb.of_le (by decide)) ..
  refine (DFunLike.congr_fun e.fderiv_eq _).trans (pd_line ?_ ?_ i t)
  · exact (ha.fderiv_right (by decide)).clm_apply contDiffAt_const
  · exact (hb.fderiv_right (by decide)).clm_apply contDiffAt_const

theorem line_weyl_real {a b : V 4 → Mat 4 4} (ha : ContDiffAt ℝ 2 a x)
    (hb : ContDiffAt ℝ 2 b x) (hd : (a x).det ≠ 0) :
    HasDerivAt (fun t : ℝ => Coord.weyl (a + t • b) x) (linWeyl a b x) 0 := by
  have hc (t : ℝ) : ContDiffAt ℝ 2 (a + t • b) x := ha.add (contDiffAt_const.smul hb)
  have d0 : (a x + (0 : ℝ) • b x).det ≠ 0 := by simpa
  have ed : (fun t : ℝ => Coord.weyl (a + t • b) x) =ᶠ[𝓝 0] fun t => weyl (a + t • b) x := by
    have h : Continuous (fun t : ℝ => a x + t • b x) := by fun_prop
    filter_upwards [h.matrix_det.continuousAt.eventually_ne d0] with t ht
    exact (weyl_real (hc t) ht).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ ed
  have d1 (i) : (DirRep.rel (0 : ℝ) 1).mat_pi 0 (duoM (dm a x i) (dm b x i))
      (fun t => dm (a + t • b) x i) := by
    have h1 : (1 : WithTop ℕ∞) ≤ 2 := by decide
    simp only [dm_real' (ha.of_le h1), dm_real' (hb.of_le h1),
      dm_real' ((hc _).of_le h1), pd_line (ha.of_le h1) (hb.of_le h1)]
    exact dir_line _ _
  have d2 (i j) : (DirRep.rel (0 : ℝ) 1).mat_pi 0 (duoM (ddm a x i j) (ddm b x i j))
      (fun t => ddm (a + t • b) x i j) := by
    simp only [ddm_real' (hc _), pp_line ha hb, ddm_real' ha, ddm_real' hb]
    exact dir_line _ _
  have hu := DirRep.invM (dir_line _ _) d0
  rw [inv_duoM hd.isUnit] at hu
  simp only [hasDerivAt_pi]
  intro i j k l
  have H := (DirRep.rel (0 : ℝ) 1).weyl_pi
    (dg' := fun t => dm (a + t • b) x) (ddg' := fun t => ddm (a + t • b) x)
    DirRep.twelfths (dir_line (a x) (b x)) hu d1 d2 i j k l
  rw [weyl_duo] at H
  exact (DirRep.diff H).hasDerivAt.congr_deriv (DirRep.deriv H)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot
