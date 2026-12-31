module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCylRules.CylAPI
import OAI.NumberTheory.Langlands.CylExtend
import OAI.LieTheory.Langlands.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open TimeGroup
open scoped Topology

theorem haveCylRules : HaveCylRules where
  rules K _ _ _ _ _ := {
    continuous := CylSmooth.continuous
    const := cylSmooth_const
    add := CylSmooth.add
    sub := CylSmooth.sub
    mul := CylSmooth.mul
    shift := by
      intro f x y h
      simp only [div_eq_mul_inv]
      exact (cylSmooth_const (scale x)).mul ((h.comp_mul_right y⁻¹).comp_mul_left x)
    flip := by
      intro f h
      have s : CylSmooth (scale (G := K)) := cylSmooth_of_time Real.contDiff_exp
      exact (s.mul h).comp_inv
    bump := by
      intro x s h
      have h' : s ∈ 𝓝ˢ ({x} : Set _) := by simpa
      simpa [Filter.EventuallyEq] using exists_cylTest_bump isCompact_singleton h' }
  pull π hπ h := ⟨h.cutoff.pull π hπ, h.smooth.comp_map π⟩
  desc := by
    intro K _ _ _ _ _ a ha
    filter_upwards [ha.cylTest.eventually] with q hq
    obtain ⟨f, hf, eq⟩ := hq
    let b : Pattern (TimeGroup q.G) := {
      carrier := tsupport f
      height := f
      isCompact := hf.hasCompactSupport
      nonneg := by
        intro x
        obtain ⟨z, rfl⟩ := map_surjective q.proj_surjective x
        exact (Function.comp_apply (f := f) ..) ▸ (eq ▸ a.nonneg z)
      upper := hf.smooth.continuous.upperSemicontinuous
      support_subset := subset_closure }
    have sm : CylSmooth f := cylSmooth_map hf.smooth (ContinuousMonoidHom.id q.G)
    refine ⟨b, ⟨⟨hf.smooth.continuous, rfl⟩, sm⟩, hf.smooth, Pattern.ext ?_ eq⟩
    rw [← ha.cutoff.tsupport_eq, eq]
    exact tsupport_proj q f

end OAI.NumberTheory.Langlands.FundamentalCurve
