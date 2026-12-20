module

public import OAI.NumberTheory.HeckeWeil.Window.Cone

/-!
# Homogeneous energies

Angular rear and its extension to slopes and momenta.
A convex angular temperature means subadditive energy.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win

/-- Rear temperature seen on whole slope cylinder. -/
def rear (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := f z.2

lemma energy_rear (f : ℝ → ℝ) (z) : energy (rear f) z = z.1 * f (z.2 / z.1) := rfl

lemma energy_rear_affine (a b : ℝ) {z} (hz : z ∈ cone cell) :
    energy (rear fun x => a * x + b) z = a * z.2 + b * z.1 := by
  rcases hz with rfl | ⟨hz, -⟩
  · simp
  · rw [energy_rear]; field_simp

lemma energy_rear_mom (f : ℝ → ℝ) (r θ) :
    energy (rear f) (mom r θ) = r * f θ := by
  rcases eq_or_ne r 0 with rfl | h
  · simp
  simp [energy_rear, h]

lemma energy_rear_smul (f : ℝ → ℝ) (a : ℝ) (z : ℝ × ℝ) :
    energy (rear f) (a • z) = a * energy (rear f) z := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  simp [energy_rear, mul_div_mul_left _ _ h, mul_assoc]

lemma IsTap.energy_add {f} (hf : IsTap f) {x y} (hx : x ∈ cone cell) (hy : y ∈ cone cell) :
    energy (rear f) (x + y) ≤ energy (rear f) x + energy (rear f) y := by
  rcases hx with rfl | ⟨hx, hx'⟩
  · simp
  rcases hy with rfl | ⟨hy, hy'⟩
  · simp
  have h := hf.convex.2 hx' hy' (by positivity : 0 ≤ x.1 / (x.1 + y.1))
    (by positivity : 0 ≤ y.1 / (x.1 + y.1)) (by field_simp)
  simp only [smul_eq_mul] at h
  rw [show x.1 / (x.1 + y.1) * (x.2 / x.1) + y.1 / (x.1 + y.1) * (y.2 / y.1)
      = (x.2 + y.2) / (x.1 + y.1) by field_simp] at h
  field_simp at h
  exact h

lemma IsTap.energy_convex {f} (hf : IsTap f) :
    ConvexOn ℝ (cone cell) (energy (rear f)) := by
  refine ⟨convex_cone_cell, ?_⟩
  intro x hx y hy _ _ ha hb _
  simpa [energy_rear_smul] using hf.energy_add (smul_mem_cone ha hx) (smul_mem_cone hb hy)

end OAI.NumberTheory.HeckeWeil.Win
