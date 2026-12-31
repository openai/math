module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Great circles

Great circles on our Cartesian unit spheres. Any two points can be joined by
a length ≤ π arc (`through`), useful e.g. in realizing angular travel budgets
for signals around the split double.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

structure GreatCircle (n : ℕ) where
  x : V n
  v : V n
  rad_x : rad x = 1
  rad_v : rad v = 1
  dot : x ⬝ᵥ v = 0

namespace GreatCircle

open Real
open scoped ContDiff

variable {n : ℕ} (c : GreatCircle n)

def pos (t : ℝ) : V n := cos t • c.x + sin t • c.v

def tangent (t : ℝ) : V n := c.pos (t + π / 2)

lemma tangent_eq (t : ℝ) : c.tangent t = (-sin t) • c.x + cos t • c.v := by
  rw [tangent, pos, cos_add_pi_div_two, sin_add_pi_div_two]

lemma pos_zero : c.pos 0 = c.x := by simp [pos]
lemma pos_pi : c.pos π = -c.x := by simp [pos]
lemma tangent_zero : c.tangent 0 = c.v := by simp [tangent_eq]

lemma pos_dot (t s : ℝ) : c.pos t ⬝ᵥ c.pos s = cos (t - s) := by
  simp only [pos, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_comm c.v c.x, c.dot, rad_eq_one.mp c.rad_x, rad_eq_one.mp c.rad_v,
    smul_eq_mul, cos_sub]
  ring

lemma rad_pos (t : ℝ) : rad (c.pos t) = 1 := by
  rw [rad_eq_one, pos_dot, sub_self, cos_zero]

lemma rad_tangent (t : ℝ) : rad (c.tangent t) = 1 := c.rad_pos _

lemma dot_tangent (t : ℝ) : c.pos t ⬝ᵥ c.tangent t = 0 := by
  rw [tangent, pos_dot, ← sub_sub, sub_self, zero_sub, cos_neg, cos_pi_div_two]

lemma contDiff_pos {k : ℕ∞ω} : ContDiff ℝ k c.pos :=
  (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)

lemma hasDerivAt_pos (t : ℝ) : HasDerivAt c.pos (c.tangent t) t := by
  rw [tangent_eq]
  exact ((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)

lemma orthogonal (hn : 2 ≤ n) (x : V n) : ∃ v, rad v = 1 ∧ x ⬝ᵥ v = 0 := by
  let d : V n →ₗ[ℝ] ℝ :=
    { toFun := dotProduct x
      map_add' := dotProduct_add x
      map_smul' := fun r y => dotProduct_smul r x y }
  have k : LinearMap.ker d ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [V] using (show 1 < n from hn))
  obtain ⟨y, hy, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  exact ⟨dir y, rad_dir ne, by rw [dir, dotProduct_smul, show x ⬝ᵥ y = 0 from hy, smul_zero]⟩

/-- A unit-speed angular arc joining the two points, including antipodal case. -/
lemma through (hn : 2 ≤ n) {x y : V n} (hx : rad x = 1) (hy : rad y = 1) :
    ∃ c : GreatCircle n, c.pos 0 = x ∧ c.pos (arccos (x ⬝ᵥ y)) = y := by
  let z := y - (x ⬝ᵥ y) • x
  have hz : x ⬝ᵥ z = 0 := by
    rw [dotProduct_sub, dotProduct_smul, rad_eq_one.mp hx, smul_eq_mul, mul_one, sub_self]
  have zz : z ⬝ᵥ z = 1 - (x ⬝ᵥ y)^2 := by
    rw [sub_dotProduct, smul_dotProduct, hz, smul_zero, sub_zero, dotProduct_comm,
      sub_dotProduct, rad_eq_one.mp hy, smul_dotProduct, smul_eq_mul, sq]
  obtain ⟨v, hv, hd, he⟩ : ∃ v, rad v = 1 ∧ x ⬝ᵥ v = 0 ∧ rad z • v = z := by
    by_cases h : z = 0
    · obtain ⟨v, hv, hd⟩ := orthogonal hn x
      exact ⟨v, hv, hd, by simp [h]⟩
    exact ⟨dir z, rad_dir h, by rw [dir, dotProduct_smul, hz, smul_zero], rad_smul_dir z⟩
  obtain ⟨lo, hi⟩ : -1 ≤ x ⬝ᵥ y ∧ x ⬝ᵥ y ≤ 1 := by
    rw [← abs_le]
    simpa [hx, hy] using abs_dotProduct_le x y
  let c : GreatCircle n := ⟨x, v, hx, hv, hd⟩
  refine ⟨c, c.pos_zero, ?_⟩
  rw [pos, cos_arccos lo hi, sin_arccos, ← zz]
  change (x ⬝ᵥ y) • x + rad z • v = y
  rw [he, add_sub_cancel]

end GreatCircle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
