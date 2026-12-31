module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Real Hilbert space duality on subspaces: Hahn–Banach and Riesz representation. -/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {B : ℝ}

/-- Represent a linear functional bounded by `B` on the unit ball of a subspace. -/
theorem represent_on (S : Submodule ℝ H) (f : S →ₗ[ℝ] ℝ)
    (hb : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ B) :
    ∃ y : H, ‖y‖ ≤ B ∧ ∀ x : S, ⟪x.val, y⟫ = f x := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 (by simp))
  have h := f.bound_of_ball_bound' zero_lt_one B fun x hx => hb x (mem_closedBall_zero_iff.mp hx)
  rw [div_one] at h
  obtain ⟨g, hg, hbg⟩ := exists_extension_norm_eq S (f.mkContinuous B h)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, ?_, fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hbg]
    exact f.mkContinuous_norm_le hB h
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact hg x

/-- Represent a bounded linear functional given by its graph. -/
theorem represent_graph (R : H → ℝ → Prop) (h0 : R 0 0)
    (ha : ∀ x r y t, R x r → R y t → R (x+y) (r+t))
    (hs : ∀ x r (c : ℝ), R x r → R (c • x) (c • r))
    (hB : 0 ≤ B) (hb : ∀ x r, R x r → ‖r‖ ≤ B * ‖x‖) :
    ∃ y : H, ‖y‖ ≤ B ∧ ∀ x r, R x r → ⟪x, y⟫ = r := by
  let G : Submodule ℝ (H × ℝ) :=
    { carrier := {p | R p.1 p.2}
      zero_mem' := h0
      add_mem' := ha _ _ _ _
      smul_mem' := fun c _ => hs _ _ c }
  let f := G.toLinearPMap
  have he : f.graph = G := by
    apply G.toLinearPMap_graph_eq
    rintro ⟨x, r⟩ h (rfl : x = 0)
    simpa using hb 0 r h
  obtain ⟨y, hy, h⟩ := represent_on f.domain f.toFun fun x hx =>
    (hb _ _ (show (_, _) ∈ G from he ▸ f.mem_graph x)).trans
      (mul_le_of_le_one_right hB hx)
  refine ⟨y, hy, fun x r hr => ?_⟩
  obtain ⟨z, hx, hr⟩ := f.mem_graph_iff.mp (he.symm ▸ (show (x, r) ∈ G from hr))
  dsimp only at hx hr
  rw [← hx, ← hr]
  exact h z

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
