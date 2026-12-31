module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Mission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.MGScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Changing units in marked spacetimes
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

open SmoothBranching.Lor
open SmoothBranching

variable (X : Mission) {a : ℝ}

/-- Zoom to length `a` (new unit as measured in old units), with new origin at
old slice-coordinate `c`. -/
abbrev zoom (a : ℝ) (c : V 3) : Mission :=
  ⟨⟨X.M, X.g.scale (a⁻¹ ^ 2), X.U⟩, fun x => X.σ (c + a • x)⟩

section

variable (ha : 0 < a) (c : V 3)

def focus (ha : 0 < a) (c : V 3) : V 3 ≃ₜ V 3 :=
  (Homeomorph.smulOfNeZero _ ha.ne').trans (Homeomorph.addLeft c)

theorem focus_apply (x : V 3) : focus ha c x = c + a • x := rfl

theorem focus_cd : ContDiff ℝ ∞ (focus ha c) :=
  contDiff_const.add (contDiff_id.const_smul a)

theorem focus_symm_cd : ContDiff ℝ ∞ (focus ha c).symm :=
  (contDiff_const.add contDiff_id).const_smul a⁻¹

theorem focus_jac (x : V 3) : jacmat (focus ha c) x = a • 1 := by
  have h : HasFDerivAt (focus ha c) (a • ContinuousLinearMap.id ℝ (V 3)) x :=
    ((hasFDerivAt_id x).const_smul a).const_add c
  rw [← jacmat_id (z := x)]
  simp [jacmat, pd, h.fderiv]
  rfl

theorem focus_data (d : Data) :
    ((d.pullback (focus ha c)).scale a⁻¹) =
      fun x => (d.h (c + a • x), a • d.k (c + a • x)) := by
  funext x
  simp only [Data.pullback, Data.scale, Data.h, Data.k, Coord.pullback,
    focus_jac, pull_smul, pull_one, focus_apply, smul_smul, ← mul_pow, inv_mul_cancel₀ ha.ne']
  simp [sq, ← mul_assoc, inv_mul_cancel₀ ha.ne']

end

open SmoothBranching.ADS.Star
section

variable [SurfaceAPI] {X} (hX : X.Valid) (ha : 0 < a) (c : V 3)
include hX ha

theorem Valid.zoom : (X.zoom a c).Valid :=
  scale_mg (remark_mg hX (focus_cd ha c) (focus_symm_cd ha c)) (inv_pos.mpr ha)

theorem Valid.zoom_data : (X.zoom a c).data =
    fun x => (X.data.h (c + a • x), a • X.data.k (c + a • x)) := by
  obtain ⟨h, e⟩ := remark_dev hX.toDev (by decide) le_rfl (focus_cd ha c) (focus_symm_cd ha c)
  exact (scale_dev h (inv_pos.mpr ha)).2.trans (by rw [e, focus_data]; rfl)

end

section

variable (ha : 0 < a) (c : V 3)
include ha

theorem zoom_cones : (X.zoom a c).g.SameCones X.g :=
  ⟨rfl, funext fun _ => funext fun _ => propext
    (X.g.scale_causal (sq_pos_of_pos (inv_pos.mpr ha)))⟩

theorem zoom_slice : (X.zoom a c).slice = X.slice :=
  (focus ha c).surjective.range_comp X.σ

theorem zoom_shadow (x) :
    (X.zoom a c).shadow x = focus ha c ⁻¹' X.shadow x := by
  unfold shadow
  rw [(X.zoom_cones ha c).causal_rel]
  rfl

theorem zoom_domain (E) :
    (X.zoom a c).domain (focus ha c ⁻¹' E) = X.domain E := by
  simp only [domain, zoom_shadow X ha, (focus ha c).surjective.preimage_subset_preimage_iff]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission
