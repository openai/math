module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-!
# Constant homothety action on geometric Cauchy data

Use throughout the mass dilation and closed insertion arguments. This
changes lengths but not coordinates. Coordinate dilations are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {P : Type}

/-- Multiply lengths by `c` (positive in applications). -/
def scale (c : ℝ) (d : CData P) : CData P :=
  (c ^ 2 • d.1, c • d.2)

variable (a b c : ℝ) (d e : CData P)

theorem fst_scale : (d.scale c).1 = c ^ 2 • d.1 := rfl
theorem snd_scale : (d.scale c).2 = c • d.2 := rfl

theorem fst_scale_apply (x : P) : (d.scale c).1 x = c ^ 2 • d.1 x := rfl
theorem snd_scale_apply (x : P) : (d.scale c).2 x = c • d.2 x := rfl

theorem scale_scale : (d.scale b).scale a = d.scale (a * b) := by
  simp only [scale, smul_smul, mul_pow]

theorem scale_one : d.scale 1 = d := by
  simp only [scale, one_pow, one_smul]

theorem scale_add : scale c (d + e) = d.scale c + e.scale c :=
  Prod.ext (smul_add _ _ _) (smul_add _ _ _)

theorem scale_sub : scale c (d - e) = d.scale c - e.scale c :=
  Prod.ext (smul_sub _ _ _) (smul_sub _ _ _)

theorem scale_inv {c : ℝ} (hc : c ≠ 0) : (d.scale c).scale c⁻¹ = d := by
  rw [scale_scale, inv_mul_cancel₀ hc, scale_one]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData
