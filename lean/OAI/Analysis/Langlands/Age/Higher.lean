module

public import OAI.Analysis.Langlands.Age.Score.Compatible
import OAI.Analysis.Langlands.Age.Extend
import OAI.Analysis.Langlands.Age.Convolve
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# Compatibility from quadratic compatibility

Convolution carries kernels up; kernel-preserving approximation gives all tests.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [CompactSpace G'] [MeasurableSpace G'] [BorelSpace G']
  {M : Score G} {M' : Score G'} {f g : Age G}
  (q : G' →ₜ* G) (hq : Function.Surjective q)


private theorem compact_p (hf : f.Compact) : (f.pull q hq).Compact := by
  obtain ⟨R,h⟩ := hf
  exact ⟨R, fun z hz => h (TimeGroup.map q z) hz⟩

variable [SecondCountableTopology G] [SecondCountableTopology G']

theorem pull_convolve (hf : f.Compact) (hg : g.Compact) :
    (f.convolve g).pull q hq = (f.pull q hq).convolve (g.pull q hq) := by
  refine sig_ext fun z => ?_
  obtain ⟨B,-,b⟩ := g.regular.bounded
  rw [sig_pull, sig_convolve hf hg, sig_convolve (compact_p q hq hf) (compact_p q hq hg),
    conv, conv, ← int_mp (kappa_preserving q hq)
      (conv_integrable f.regular.integrable g.regular.measurable b _).aestronglyMeasurable]
  simp

namespace Score

theorem Compatible.of_Q (s : M.Sound) (rich : Rich G) (s' : M'.Sound)
    (h : ∀ f : Age G, M'.Q (f.pull q hq) = M.Q f) :
    M.Compatible M' q hq := by
  have hi (f g : Age G) : ⟪M'.vec (f.pull q hq), M'.vec (g.pull q hq)⟫ =
      ⟪M.vec f, M.vec g⟫ := by
    have t := h (f + g)
    rw [pull_add, Q_add, Q_add, h, h] at t
    exact add_left_cancel t
  have hn (f : Age G) : ‖M'.vec (f.pull q hq)‖ = ‖M.vec f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hi,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have c (g : Age G) : Continuous fun z => M.K g (TimeGroup.map q z) :=
    (M.continuous_K g).comp (TimeGroup.map q).continuous
  have k {f : Age G} (ht : M.Test f) :
      M'.Kernel (f.pull q hq) (fun z => M.K f (TimeGroup.map q z)) := by
    obtain ⟨D,d⟩ := M.bounded_K f
    refine ⟨c f, ⟨D, fun z => d _⟩, fun g => ?_⟩
    obtain ⟨p,hp,t,k,B,b⟩ := s.exists_conv_test_approx rich ht
    have lim : Tendsto (fun n => M'.vec ((p n).pull q hq)) atTop
        (𝓝 (M'.vec (f.pull q hq))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [← map_sub, ← pull_sub, hn, map_sub]
      exact tendsto_iff_norm_sub_tendsto_zero.mp t.vec
    refine tendsto_nhds_unique ((tendsto_const_nhds.inner lim).congr
      (f₂ := fun n => ∫ z, g.sig z * M.K (p n) (TimeGroup.map q z) ∂kappa G') ?_) ?_
    · intro n
      obtain ⟨a,e,ha,he,eq⟩ := hp n
      rw [eq, pull_convolve q hq ha he,
        (s'.convolution _ _ (compact_p q hq ha) (compact_p q hq he)).inner]
      simp_rw [pull_check, pull_right, hi, s.K_convolve ha he]
    · refine tendsto_integral_of_dominated_convergence _
        (fun n => g.regular.integrable.aestronglyMeasurable.mul (c _).aestronglyMeasurable)
        (g.regular.integrable.abs.mul_const B) (fun n => ae_of_all _ fun z => ?_)
        (ae_of_all _ fun z => (k _).const_mul _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (b n _) (abs_nonneg _)
  have t {f} (ht : M.Test f) : M'.Test (f.pull q hq) := ⟨_,k ht⟩
  exact ⟨hi,t,fun ht z => congrFun (s'.Kernel_unique (t ht).kernel (k ht)) z⟩

end Score
end OAI.Analysis.Langlands.Age
