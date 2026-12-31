module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
import OAI.Analysis.Langlands.Age.Convolve
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.Analysis.Langlands.Age.Extend

/-!
Adequacy guard for the class used to test the first-order condition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum

open Analysis.Langlands.Age _root_.MeasureTheory TimeGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

theorem tile_sub_dense : Dense {x : R.M.Space |
    ∃ f g, R.Tile f ∧ R.Tile g ∧ x = R.M.vec f - R.M.vec g} := by
  have s := R.valid.toSound
  have r := R.valid.rich
  apply Dense.of_closure
  apply (s.dense_compact_tests r).mono
  rintro _ ⟨a, ⟨-, test⟩, rfl⟩
  obtain ⟨p, hp, lim, -⟩ := s.exists_conv_test_approx r test
  apply mem_closure_of_tendsto lim.vec
  refine Filter.Eventually.of_forall fun n ↦ ?_
  obtain ⟨f, g, hf, hg, e⟩ := hp n
  rw [e]
  let b := (|f|).convolve |g|
  have t : R.Tile b :=
    ⟨convolve_nonneg hf.abs hg.abs (abs_nonneg _) (abs_nonneg _),
     hf.abs.convolve hg.abs, continuous_convolve hf.abs hg.abs,
     s.test_convolve hf.abs hg.abs⟩
  refine ⟨f.convolve g + b, b, ⟨?_, (hf.convolve hg).add t.compact,
    (continuous_convolve hf hg).add t.continuous,
    (s.test_convolve hf hg).add t.test⟩, t, by simp⟩
  intro z
  change 0 ≤ f.convolve g z + (|f|).convolve |g| z
  rw [convolve_apply hf hg, convolve_apply hf.abs hg.abs]
  have := abs_integral_le_integral_abs (μ := kappa R.G) (f := fun y => f y * g (y⁻¹ * z))
  simpa only [abs_mul, abs_apply] using neg_le_iff_add_nonneg.mp (abs_le.mp this).1

end OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
