module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Face
public import OAI.NumberTheory.BSD.C04.Herm.Norm
import OAI.NumberTheory.BSD.C04.Face.Basis
import OAI.NumberTheory.BSD.C04.Herm.Topology

/-!
# Continuity and polynomial bounds on capacity
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

namespace Select
/-- Polynomial bound on a homogeneous function, with an extra parameter r. -/
lemma homogeneous_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) {k : ℕ}
    (hs : ∀ {t : ℝ}, 0 < t → ∀ x, f (t • x) = t ^ k * f x) (B : ℝ) :
    ∃ C : ℝ, ∀ (x : E) (r : ℝ), 0 < r → ‖x‖ ≤ B * r → |f x| ≤ C * r ^ k := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:E) B).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun x r hr hx => ?_⟩
  have hm : r⁻¹ • x ∈ Metric.closedBall (0:E) B := by
    rwa [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul, div_le_iff₀ hr]
  have h := hC _ hm
  rwa [hs (inv_pos.mpr hr), Real.norm_eq_abs, abs_mul,
    abs_of_pos (pow_pos (inv_pos.mpr hr) k), inv_pow, ← div_eq_inv_mul,
    div_le_iff₀ (pow_pos hr _)] at h

end Select

namespace DFace
variable {ι : Bool → Type} [∀ b, Finite (ι b)] (f : DFace ι)

lemma continuous_capacity : Continuous f.cap := by
  unfold cap Face.cap Face.eff
  fun_prop

lemma capacity_smul {t : ℝ} (ht : 0 ≤ t) (W : DWidth ι) :
    f.cap (t • W) = t ^ f.dim * f.cap W := by
  rw [cap, cap, Pi.smul_apply, Pi.smul_apply,
    Face.cap_smul _ ht, Face.cap_smul _ ht, dim, pow_add]
  exact mul_mul_mul_comm ..

lemma capacity_bound :
    ∃ C : ℝ, ∀ W : DWidth ι, |f.cap W| ≤ C * (1 + ‖W‖) ^ f.dim := by
  obtain ⟨C,h⟩ := Select.homogeneous_bound f.continuous_capacity
    (fun ht => f.capacity_smul ht.le) 1
  exact ⟨C, fun W => h W (1 + ‖W‖) (by positivity) (by simp)⟩

end DFace
end OAI.NumberTheory.BSD.C05
