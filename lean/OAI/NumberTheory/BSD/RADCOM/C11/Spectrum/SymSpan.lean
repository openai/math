module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymMat
import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymPos

/-!
# Rank one support

If a PSD real symmetric form vanishes on the hyperplane orthogonal to a vector `w`,
then it belongs to the span of `sq w`. If also supported on a different line, the two
constraints intersect trivially; we use a coordinate minor to certify this independence.
For channel monotonicity in C11.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Energy.SymMat
open Matrix

variable {ι : Type*} [Fintype ι] {A : SymMat ι} {w v : ι → ℝ}

/-- If a PSD form vanishes at `y`, so does the polarization against any vector. -/
theorem ev_eq_zero_right_of_nonneg (hA : 0 ≤ A) {y : ι → ℝ}
    (hy : A.ev y y = 0) (x : ι → ℝ) :
    A.ev x y = 0 := by
  have h := ev_sq_le hA x y
  rw [hy, mul_zero] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (_root_.sq_nonneg _))

/-- Vanishing on an orthogonal hyperplane. -/
theorem mem_span_sq_of_vanish (hA : 0 ≤ A)
    (h : ∀ x, w ⬝ᵥ x = 0 → A.ev x x = 0) :
    A ∈ ℝ ∙ sq w := by
  by_cases hw : w = 0
  · have : A = 0 := ext_ev fun x => by
      rw [map_zero, LinearMap.zero_apply, LinearMap.zero_apply, h _ (by simp [hw])]
    rw [this]
    exact Submodule.zero_mem _
  let p := (w ⬝ᵥ w)⁻¹ • w
  have hp : w ⬝ᵥ p = 1 := by
    have := mt dotProduct_self_eq_zero.mp hw
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ this]
  have lin (x y : ι → ℝ) : A.ev x y = (w ⬝ᵥ y) * A.ev x p := by
    have ht := ev_eq_zero_right_of_nonneg hA
      (h (y - (w ⬝ᵥ y) • p) (by
        rw [dotProduct_sub, dotProduct_smul, hp, smul_eq_mul, mul_one, sub_self]))
      x
    rw [map_sub, map_smul, smul_eq_mul] at ht
    exact sub_eq_zero.mp ht
  refine Submodule.mem_span_singleton.mpr ⟨A.ev p p, ext_ev fun x => ?_⟩
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, ev_sq,
    lin x x, ev_comm _ x, lin p x]
  ring

theorem ev_zero_of_mem_span_sq (h : A ∈ ℝ ∙ sq w)
    {y : ι → ℝ} (hy : w ⬝ᵥ y = 0) (x : ι → ℝ) :
    A.ev x y = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ev_sq,
    hy, mul_zero, smul_zero]

theorem eq_zero_of_mem_span_sq (hw : A ∈ ℝ ∙ sq w) (hv : A ∈ ℝ ∙ sq v)
    (h : ∃ i j, w i * v j ≠ w j * v i) :
    A = 0 := by
  classical
  obtain ⟨i, j, h⟩ := h
  let x : ι → ℝ := Pi.single i (v j) - Pi.single j (v i)
  have hx : v ⬝ᵥ x = 0 := by
    rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm, sub_self]
  have hn : w ⬝ᵥ x ≠ 0 := by
    rw [dotProduct_sub, dotProduct_single, dotProduct_single]
    exact sub_ne_zero.mpr h
  have e := ev_zero_of_mem_span_sq hv hx x
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, ev_sq] at e
  rw [(mul_eq_zero.mp e).resolve_right (mul_ne_zero hn hn), zero_smul]

end OAI.NumberTheory.BSD.RADCOM.Energy.SymMat
