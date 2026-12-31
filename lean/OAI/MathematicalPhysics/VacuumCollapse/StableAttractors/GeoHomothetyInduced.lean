module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoHomothetyBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Scaling of induced data in coordinates

Since the coordinate unit normal is given by a specific homogeneous
formula, these identities hold unconditionally, not just pointwise on
a spacelike region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

variable {P : Type}

theorem CData.eval_scale (c : ℝ) (d : CData P) (p : P) :
    (d.scale c).eval p = (c ^ 2 • (d.eval p).1, c • (d.eval p).2) := rfl

theorem CData.eval_scale_congr {d e : CData P} {p q : P}
    (h : d.eval p = e.eval q) (c : ℝ) :
    (d.scale c).eval p = (e.scale c).eval q := by
  rw [eval_scale, eval_scale, h]

theorem CData.pull_scale (φ : X 3 → X 3) (c : ℝ) (d : CData (X 3)) :
    (d.scale c).pull φ = (d.pull φ).scale c :=
  Prod.ext (pullMetric_smul _ _ _) (pullMetric_smul _ _ _)

namespace Mat

variable {d n : ℕ} {c : ℝ}

theorem smul_proj (hc : c ≠ 0) (g : Mat d) (A : Mat d n) :
    proj (c • g) A = proj g A := by
  unfold proj
  rw [smul_pull, inv_smul, mm_smul, smul_mm, mm_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

private theorem normalize_scale (hc : 0 < c) (g : Mat d) (w : X d) :
    let w' := (c ^ 2)⁻¹ • w
    (Real.sqrt (-bil (c ^ 2 • g) w' w'))⁻¹ • w'
      = c⁻¹ • (Real.sqrt (-g.bil w w))⁻¹ • w := by
  dsimp only
  rw [smul_bil, bil_smul_left, bil_smul_right]
  simp only [smul_eq_mul]
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ hc.ne'), ← mul_neg,
    Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hc.le,
    mul_inv_rev, _root_.inv_inv, smul_smul, smul_smul]
  rw [sq, mul_inv_rev c, mul_assoc _ c, mul_inv_cancel_left₀ hc.ne',
    mul_comm _ c⁻¹]

theorem unitNormal_scale (hc : 0 < c) (g : Mat (n + 1)) (τ : X (n + 1)) (A : Mat (n + 1) n) :
    unitNormal (c ^ 2 • g) τ A = c⁻¹ • g.unitNormal τ A := by
  dsimp only [unitNormal]
  simp_rw [inv_smul, smul_mv, ← smul_neg,
    smul_proj (pow_ne_zero _ hc.ne'), mv_smul, ← smul_sub]
  exact normalize_scale hc _ _

end Mat

theorem induced_scale {c : ℝ} (hc : 0 < c) (F : X 3 → X 4)
    (g : X 4 → Mat 4) (τ : X 4 → X 4) :
    induced F (c ^ 2 • g) τ = (induced F g τ).scale c := by
  refine Prod.ext (pullMetric_smul _ _ _) ?_
  funext x
  simp only [induced, Pi.smul_apply, Mat.unitNormal_scale hc, second_scale hc.ne',
    CData.snd_scale]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
