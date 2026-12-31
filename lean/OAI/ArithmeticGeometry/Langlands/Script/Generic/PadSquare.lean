module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPAPI
import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeedGrow
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Increasing to a scalar-square width
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion Filter

variable {d : Type}

theorem ss_nonneg (m : ℕ) : (ss d m).Nonneg := by
  rw [ss, Width.nonneg_diag_iff]
  exact fun _ => sq_nonneg _

theorem ss_large [Finite d] (W : Width d) :
    ∀ᶠ m in atTop, (ss d m - W).Nonneg := by
  classical
  let := Fintype.ofFinite d
  have h : Tendsto (fun m : ℕ => (m : ℚ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (Width.positive_one.eventually_smul_sub W)] with m hm
  have he : ss d m = (m : ℚ)^2 • (1 : Width d) := by
    apply Width.ext
    intro i j
    simp [ss, Width.diag_val, Matrix.one_apply, Matrix.diagonal_apply]
  rw [he]
  exact hm.nonneg

variable [Division] [TorsionData] [TorsionLaws] [Fintype d]

theorem pad_square (W : Width d) (c : Param d) :
    ∃ m : ℕ, 0 < m ∧ ∃ f ∈ gamma (ss d m - W), f c = 1 := by
  obtain ⟨m, hm, he⟩ := ((eventually_gt_atTop 0).and (ss_large W)).exists
  obtain ⟨s⟩ := seed_exists _ he
  obtain ⟨j, hj⟩ := s.nonzero c
  exact ⟨m, hm, _, (gamma _).smul_mem (s.f j c)⁻¹ (s.mem j), inv_mul_cancel₀ hj⟩

end OAI.ArithmeticGeometry.Langlands.Script.Generic
