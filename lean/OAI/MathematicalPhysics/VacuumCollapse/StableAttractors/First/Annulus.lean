module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core

/-!
# Reducing to a compact annulus

Elementary API used with base `b = 2` for dyadic rescaling or `b = 2^k` to reduce
modulo one DSS period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Annulus

set_option autoImplicit false
@[expose] public section
noncomputable section

variable {d k : ℕ} {b : ℝ}

def shell (b : ℝ) : Set (X d) :=
  {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ b}

lemma ne_zero {x : X d} (hx : x ∈ shell b) : x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le hx.1)

lemma compact (b : ℝ) : IsCompact (shell (d := d) b) :=
  (isCompact_closedBall 0 b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
    (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)

lemma factor_pos {t : ℝ} (ht : 0 < t) (hb : 1 < b) :
    ∃ i : ℤ, ∃ r ∈ Set.Icc 1 b, t = b ^ i * r := by
  obtain ⟨i, hi, hi'⟩ := exists_mem_Ico_zpow ht hb
  have hb := zero_lt_one.trans hb
  have h := zpow_pos hb i
  rw [zpow_add_one₀ hb.ne'] at hi'
  exact ⟨i, (b ^ i)⁻¹ * t,
    ⟨(le_inv_mul_iff₀ h).mpr (by rwa [mul_one]), (inv_mul_le_iff₀ h).mpr hi'.le⟩,
    (mul_inv_cancel_left₀ h.ne' t).symm⟩

lemma move (hb : 1 < b) {x : X d} (hx : x ≠ 0) :
    ∃ i : ℤ, (b ^ i)⁻¹ • x ∈ shell b := by
  obtain ⟨i, r, hr, eqn⟩ := factor_pos (norm_pos_iff.mpr hx) hb
  have h := zpow_pos (zero_lt_one.trans hb) i
  refine ⟨i, show ‖_‖ ∈ Set.Icc _ _ from ?_⟩
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), eqn, inv_mul_cancel_left₀ h.ne']

lemma probe (hb : 1 < b) {x : ℋ (X d)} (hx : Ev (x ≠ 0)) :
    ∃ (i : ℋ ℤ) (x₀ : X d), x₀ ≠ 0 ∧ Cv ((b ^ i)⁻¹ • x) x₀ := by
  obtain ⟨i, hi⟩ := Ev.exists_iff.mp (hx.mono (move hb))
  obtain ⟨y, hy, h⟩ := exists_cv_mem (compact _) hi
  exact ⟨i, y, ne_zero hy, h⟩

variable {E : Type} {f : X d → E}

lemma scale (hf : DSS.Per k f) (i : ℤ) (x : X d) :
    f (((2 : ℝ) ^ k) ^ i • x) = f x := by
  have h := congrFun (hf.patch_periodic.zsmul i 0) x
  simpa only [DSS.patch, smul_eq_mul, zero_add, mul_comm i, zpow_mul, zpow_natCast,
    zpow_zero, one_smul] using h

lemma scale_inv (hf : DSS.Per k f) (i : ℤ) (x : X d) :
    f ((((2 : ℝ) ^ k) ^ i)⁻¹ • x) = f x := by
  rw [← zpow_neg, scale hf]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Annulus
