module

public import OAI.Analysis.Langlands.Age.Laws

/-!
# Kernel calculus
-/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace

open MeasureTheory Filter Set Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age
open NumberTheory.Langlands.TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Score

open NumberTheory.Langlands

variable {M : Score G} {f g : Age G} {k l : TimeGroup G → ℝ}

theorem Test.kernel (hf : M.Test f) : M.Kernel f (M.K f) := by
  rw [K, dite_eq_left hf]
  exact hf.choose_spec

theorem continuous_K (M : Score G) (f : Age G) : Continuous (M.K f) := by
  by_cases h : M.Test f
  · exact h.kernel.continuous
  · rw [K, dite_eq_right h]; exact continuous_const

theorem bounded_K (M : Score G) (f : Age G) : ∃ C, ∀ z, |M.K f z| ≤ C := by
  by_cases h : M.Test f
  · exact h.kernel.bounded
  · rw [K, dite_eq_right h]; exact ⟨0, by simp⟩

theorem continuous_r (M : Score G) (f : Age G) : Continuous (M.r f) :=
  (continuous_const.add (continuous_u.mul continuous_const)).sub
    (continuous_rt.mul (continuous_K ..))

theorem Test.inner (hf : M.Test f) (g : Age G) :
    ⟪M.vec g, M.vec f⟫ = ∫ z, g.sig z * M.K f z ∂kappa G := hf.kernel.inner g

theorem Kernel.integrable (h : M.Kernel f k) (g : Age G) :
    Integrable (fun z => g.sig z * k z) (kappa G) := by
  obtain ⟨C, hb⟩ := h.bounded
  refine (g.regular.integrable.abs.mul_const C).mono'
    (g.regular.measurable.mul h.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)

theorem Test.integrable_K (hf : M.Test f) (g : Age G) :
    Integrable (fun z => g.sig z * M.K f z) (kappa G) := hf.kernel.integrable g

private theorem mul_r (M : Score G) (g f : Age G) (z) :
    g z * M.r f z = g z * V f + (u z * g z) * H f - g.sig z * M.K f z := by
  rw [r, sig_apply]
  ring

theorem Test.integrable_r (hf : M.Test f) (g : Age G) :
    Integrable (fun z => g z * M.r f z) (kappa G) := by
  simp_rw [mul_r]
  exact ((g.integrable.mul_const _).add (g.integrable_u.mul_const _)).sub
    (hf.integrable_K g)

theorem Test.I (hf : M.Test f) (g : Age G) :
    M.I g f = ∫ z, g z * M.r f z ∂kappa G := by
  simp_rw [mul_r]
  have i₁ := g.integrable.mul_const (V f)
  have i₂ := g.integrable_u.mul_const (H f)
  have i : Integrable (fun z => g z * V f + u z * g z * H f) (kappa G) := i₁.add i₂
  rw [I_def, hf.inner, integral_sub i (hf.integrable_K _),
    integral_add i₁ i₂, integral_mul_const, integral_mul_const, ← H_def, ← V_def]
  ring

namespace Kernel

theorem test (hf : M.Kernel f k) : M.Test f := ⟨_, hf⟩

theorem K_eq (hf : M.Kernel f k) (h : M.Sound) : M.K f = k :=
  h.Kernel_unique hf.test.kernel hf

theorem of_null (hf : M.Null f) : M.Kernel f 0 where
  continuous := continuous_const
  bounded := ⟨0, by simp⟩
  inner g := by simp [hf.vec]

theorem add (hf : M.Kernel f k) (hg : M.Kernel g l) :
    M.Kernel (f + g) (k + l) where
  continuous := hf.continuous.add hg.continuous
  bounded := by
    obtain ⟨C, hC⟩ := hf.bounded
    obtain ⟨D, hD⟩ := hg.bounded
    exact ⟨_, fun z => (abs_add_le ..).trans (add_le_add (hC z) (hD z))⟩
  inner x := by
    simp_rw [Pi.add_apply, mul_add]
    rw [integral_add (hf.integrable _) (hg.integrable _), map_add, inner_add_right,
      hf.inner, hg.inner]

theorem smul (hf : M.Kernel f k) (c : ℝ) : M.Kernel (c • f) (c • k) where
  continuous := continuous_const.smul hf.continuous
  bounded := by
    obtain ⟨C, hC⟩ := hf.bounded
    refine ⟨|c| * C, fun z => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)
  inner x := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (x.sig _) c]
    rw [integral_const_mul, ← hf.inner, map_smul, real_inner_smul_right]

end Kernel

private theorem inner_eq_of_Q (t : Age G →ₗ[ℝ] Age G) (ht : ∀ f, M.Q (t f) = M.Q f)
    (f g : Age G) : ⟪M.vec (t f), M.vec (t g)⟫ = ⟪M.vec f, M.vec g⟫ := by
  have h := ht (f + g)
  rw [map_add, Q_add, Q_add, ht, ht] at h
  exact add_left_cancel h

namespace Sound

theorem inner_check (h : M.Sound) (f g : Age G) :
    ⟪M.vec f.check, M.vec g.check⟫ = ⟪M.vec f, M.vec g⟫ :=
  inner_eq_of_Q checkLinear h.Q_check f g

theorem inner_left (h : M.Sound) (f g : Age G) (a) :
    ⟪M.vec (f.left a), M.vec (g.left a)⟫ = ⟪M.vec f, M.vec g⟫ :=
  inner_eq_of_Q (leftLinear a) (fun _ => h.Q_left _ _) f g

theorem inner_right (h : M.Sound) (f g : Age G) (a) :
    ⟪M.vec (f.right a), M.vec (g.right a)⟫ = ⟪M.vec f, M.vec g⟫ :=
  inner_eq_of_Q (rightLinear a) (fun _ => h.Q_right _ _) f g

end Sound

namespace Kernel

theorem check (hf : M.Kernel f k) (h : M.Sound) :
    M.Kernel f.check (fun z => k z⁻¹) where
  continuous := hf.continuous.comp continuous_inv
  bounded := hf.bounded.imp fun _ hb _ => hb _
  inner x := by
    rw [← h.inner_check, check_check, hf.inner,
      ← int_mp (Measure.measurePreserving_inv _) (hf.integrable x.check).aestronglyMeasurable]
    simp

theorem left (hf : M.Kernel f k) (h : M.Sound) (a) :
    M.Kernel (f.left a) (fun z => k (a⁻¹ * z)) where
  continuous := hf.continuous.comp (by fun_prop)
  bounded := hf.bounded.imp fun _ hb _ => hb _
  inner x := by
    rw [← h.inner_left _ _ a⁻¹, left_left, inv_mul_cancel, left_one, hf.inner,
      ← int_mp (measurePreserving_mul_left _ a⁻¹)
        (hf.integrable (x.left a⁻¹)).aestronglyMeasurable]
    simp

theorem right (hf : M.Kernel f k) (h : M.Sound) (a) :
    M.Kernel (f.right a) (fun z => k (z * a⁻¹)) where
  continuous := hf.continuous.comp (by fun_prop)
  bounded := hf.bounded.imp fun _ hb _ => hb _
  inner x := by
    rw [← h.inner_right _ _ a⁻¹, right_right, mul_inv_cancel, right_one, hf.inner,
      ← int_mp (measurePreserving_mul_right _ a⁻¹)
        (hf.integrable (x.right a⁻¹)).aestronglyMeasurable]
    simp

end Kernel

theorem Null.test (hf : M.Null f) : M.Test f := (Kernel.of_null hf).test
theorem Null.K (hf : M.Null f) (h : M.Sound) : M.K f = 0 := (Kernel.of_null hf).K_eq h

namespace Test

theorem zero : M.Test 0 := M.null_zero.test
theorem add (hf : M.Test f) (hg : M.Test g) : M.Test (f + g) :=
  (hf.kernel.add hg.kernel).test
theorem smul (hf : M.Test f) (c : ℝ) : M.Test (c • f) := (hf.kernel.smul c).test
theorem neg (hf : M.Test f) : M.Test (-f) := by simpa using hf.smul (-1)
theorem sub (hf : M.Test f) (hg : M.Test g) : M.Test (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem check (hf : M.Test f) (h : M.Sound) : M.Test f.check := (hf.kernel.check h).test
theorem left (hf : M.Test f) (h : M.Sound) (a) : M.Test (f.left a) := (hf.kernel.left h a).test
theorem right (hf : M.Test f) (h : M.Sound) (a) : M.Test (f.right a) :=
  (hf.kernel.right h a).test

theorem K_add (hf : M.Test f) (hg : M.Test g) (h : M.Sound) :
    M.K (f + g) = M.K f + M.K g :=
  (hf.kernel.add hg.kernel).K_eq h

theorem K_smul (hf : M.Test f) (h : M.Sound) (c : ℝ) :
    M.K (c • f) = c • M.K f :=
  (hf.kernel.smul c).K_eq h

theorem K_check (hf : M.Test f) (h : M.Sound) (z) :
    M.K f.check z = M.K f z⁻¹ := congrFun ((hf.kernel.check h).K_eq h) _
theorem K_left (hf : M.Test f) (h : M.Sound) (a z) :
    M.K (f.left a) z = M.K f (a⁻¹ * z) := congrFun ((hf.kernel.left h a).K_eq h) _
theorem K_right (hf : M.Test f) (h : M.Sound) (a z) :
    M.K (f.right a) z = M.K f (z * a⁻¹) := congrFun ((hf.kernel.right h a).K_eq h) _

theorem r_add (hf : M.Test f) (hg : M.Test g) (h : M.Sound) :
    M.r (f + g) = M.r f + M.r g := by
  ext
  simp [r, hf.K_add hg h]
  ring

theorem r_smul (hf : M.Test f) (h : M.Sound) (c : ℝ) :
    M.r (c • f) = c • M.r f := by
  ext
  simp [r, hf.K_smul h]
  ring

theorem r_check (hf : M.Test f) (h : M.Sound) (z) :
    M.r f.check z = u z * M.r f z⁻¹ := by
  simp [r, hf.K_check h, ← rt_mul_rt]
  field_simp [(rt_pos z).ne']
  ring

theorem r_left (hf : M.Test f) (h : M.Sound) (a z) :
    M.r (f.left a) z = rt a * M.r f (a⁻¹ * z) := by
  simp [r, hf.K_left h, ← rt_mul_rt]
  field_simp [(rt_pos a).ne']

theorem r_right (hf : M.Test f) (h : M.Sound) (a z) :
    M.r (f.right a) z = rt a * M.r f (z * a⁻¹) := by
  simp [r, hf.K_right h, ← rt_mul_rt]
  field_simp [(rt_pos a).ne']

end Test

def tests (M : Score G) : Submodule ℝ (Age G) where
  carrier := {f | M.Test f}
  zero_mem' := Test.zero
  add_mem' := Test.add
  smul_mem' c _ hf := Test.smul hf c

namespace Sound

theorem test_convolve (h : M.Sound) (hf : f.Compact) (hg : g.Compact) :
    M.Test (f.convolve g) := (h.convolution _ _ hf hg).test

theorem K_convolve (h : M.Sound) (hf : f.Compact) (hg : g.Compact) (z) :
    M.K (f.convolve g) z = ⟪M.vec (f.check.right z), M.vec g⟫ :=
  congrFun ((h.convolution _ _ hf hg).K_eq h) _

private theorem norm_of (h : M.Q f = M.Q g) : ‖M.vec f‖ = ‖M.vec g‖ := by
  rw [Q, Q] at h
  nlinarith [norm_nonneg (M.vec f), norm_nonneg (M.vec g)]

theorem norm_check (h : M.Sound) (f) : ‖M.vec f.check‖ = ‖M.vec f‖ := norm_of (h.Q_check f)
theorem norm_left (h : M.Sound) (f a) : ‖M.vec (f.left a)‖ = ‖M.vec f‖ := norm_of (h.Q_left f a)
theorem norm_right (h : M.Sound) (f a) : ‖M.vec (f.right a)‖ = ‖M.vec f‖ :=
  norm_of (h.Q_right f a)

theorem K_convolve_le (h : M.Sound) (hf : f.Compact) (hg : g.Compact) (z) :
    |M.K (f.convolve g) z| ≤ ‖M.vec f‖ * ‖M.vec g‖ := by
  rw [h.K_convolve hf hg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [h.norm_right, h.norm_check]

end Sound
end Score
end OAI.Analysis.Langlands.Age
