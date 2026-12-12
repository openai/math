module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Parameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Basic

/-!
Absolute estimates from the ScaledFamily calculus.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology
/-- An eventual inequality for all vanishing weights holds with absolute additive error. -/
theorem absolute_upper {X : Sort*} {cost : X → ℝ}
    (h : ∀ (x : ℕ → X) (s : OAI.Analysis.Scale ℕ), Tendsto s.weight s.U (𝓝 0) →
      s.eval (fun n => cost (x n)) ≤ 0) : ∃ P : ℕ, ∀ y, cost y ≤ P := by
  by_contra! g
  choose x r using g
  have p n : 0 < cost (x n) := (Nat.cast_nonneg _).trans_lt (r n)
  let s : OAI.Analysis.Scale ℕ :=
    ⟨Ultrafilter.of atTop, fun n => (cost (x n))⁻¹, fun n => inv_nonneg.mpr (p n).le⟩
  have grows : Tendsto (fun n : ℕ => (n:ℝ)) s.U atTop :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  have low := h x s (tendsto_atTop_mono (fun n => (r n).le) grows).inv_tendsto_atTop
  have eq : s.eval (fun n => cost (x n)) = algebraMap ℝ _ 1 := by
    rw [s.eval_tendsto_iff]
    exact tendsto_const_nhds.congr (fun n => (inv_mul_cancel₀ (p n).ne').symm)
  rw [eq,map_one] at low
  exact zero_lt_one.not_ge low

end OAI.AlgebraicGeometry.ZilberPink.Grid
