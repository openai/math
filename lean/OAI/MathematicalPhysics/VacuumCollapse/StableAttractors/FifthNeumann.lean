module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRounding

/-!
# Truncated Neumann series

Finite linear algebra through a chosen number of terms (even when
not modeling bounded operators on a complete normed space),
for constructing the resolvents needed for Hensel lifting. Includes
a convenient internal iteration depth.

Shared between Master and DAC.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Neumann

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
  (L : E →ₗ[ℝ] E)

/-- Sum from the identity, with `n` terms. -/
def neumann : ℕ → (E →ₗ[ℝ] E)
  | 0 => 0
  | n+1 => LinearMap.id + L.comp (neumann n)

theorem neumann_zero (v : E) : neumann L 0 v = 0 := rfl

theorem neumann_succ (n : ℕ) (v : E) :
    neumann L (n+1) v = v + L (neumann L n v) := rfl

theorem neumann_comm (n : ℕ) (v : E) :
    neumann L n (L v) = L (neumann L n v) := by
  induction n with
  | zero => rw [neumann_zero, neumann_zero, map_zero]
  | succ n ih => rw [neumann_succ, neumann_succ, ih, map_add]

/-- Sum of the first `n` *positive* powers. -/
def corr (n : ℕ) : E →ₗ[ℝ] E :=
  L.comp (neumann L n)

theorem id_corr (n : ℕ) (v : E) : neumann L (n+1) v = v + corr L n v := rfl

/-- Computing the sum of positive powers on a direct summand. -/
theorem corr_lift (up : E →ₗ[ℝ] F) (dn : F →ₗ[ℝ] E) (h : ∀ v, dn (up v) = v) (n : ℕ) :
    corr (up.comp (L.comp dn)) n = up.comp ((corr L n).comp dn) := by
  apply LinearMap.ext
  intro x
  unfold corr
  simp only [LinearMap.comp_apply]
  suffices dn (neumann (up.comp (L.comp dn)) n x) = neumann L n (dn x) by rw [this]
  induction n with
  | zero => rw [neumann_zero, neumann_zero, map_zero]
  | succ n ih =>
    rw [neumann_succ, neumann_succ, map_add, LinearMap.comp_apply, LinearMap.comp_apply, h, ih]

end Neumann
end

namespace Scale

variable (K : Scale)

/-- Subpower iteration depth for geometric contractions; use one more step
for a convenient final iteration. -/
def slowSteps : ℋ ℕ := ⌈Real.log K.val ^ 2⌉₊

theorem slowSteps_bd : K.Bd 0 (Nat.cast (R := ℝ) (K.slowSteps + 1)) := by
  have h := K.log_mag.bd.pow 2
  rw [zero_mul] at h
  simp only [Nat.cast_add, Nat.cast_one]
  exact (h.ceil le_rfl).add (K.const_bd 1)

theorem slowSteps_negl : K.Negl ((1 / 2 : ℝ) ^ (K.slowSteps + 1)) := by
  intro _ a _
  have hn : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h : Ev (a / Real.log (1 / 2) ≤ Real.log K.val) :=
    K.log_tendsto.eventually (Filter.eventually_ge_atTop _)
  evt [h]
  rw [Real.norm_of_nonneg (by positivity), ← Real.log_le_log_iff
    (by positivity) (Real.rpow_pos_of_pos K.pos _), Real.log_pow, Real.log_rpow K.pos]
  calc
    _ ≤ Real.log K.val ^ 2 * Real.log (1 / 2) :=
      mul_le_mul_of_nonpos_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))) hn.le
    _ ≤ _ := by
      rw [sq, mul_assoc, mul_comm a]
      exact mul_le_mul_of_nonneg_left ((div_le_iff_of_neg hn).mp h) (Real.log_pos K.one_lt).le

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
