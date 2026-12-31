module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Mollification through parameter zero
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

open MeasureTheory
open scoped ContDiff

variable {d : ℕ}

-- begin internal
-- Package compactly supported differentiation under the integral sign
-- as a special case of parameter-dependent convolution.

private theorem contDiff_integral_aux {k : ℕ∞}
    {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : P → X d → F} (hg : ContDiff ℝ k (Function.uncurry g))
    {K : Set (X d)} (hc : IsCompact K) (hs : ∀ p x, x ∉ K → g p x = 0) :
    ContDiff ℝ k (fun p => ∫ x, g p x) := by
  have h := contDiffOn_convolution_left_with_param_comp
    (ContinuousLinearMap.lsmul ℝ ℝ).flip (f := fun _ => 1) (g := g) (μ := volume)
    (contDiffOn_const (c := (0 : X d))) isOpen_univ hc
    (fun p x _ => hs p x) continuous_const.locallyIntegrable hg.contDiffOn
  change ContDiffOn ℝ k (fun p => ∫ x, (1 : ℝ) • g p x) univ at h
  simpa only [one_smul, contDiffOn_univ] using h

-- end internal

/-- Family through a given function with smooth approximants at nonzero parameters. -/
theorem smooth_family {k : ℕ∞}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X d → F} (hf : ContDiff ℝ k f) :
    ∃ g : ℝ → X d → F, ContDiff ℝ k (Function.uncurry g) ∧
      g 0 = f ∧ (∀ ε ≠ 0, ContDiff ℝ ∞ (g ε)) ∧
      ∃ b : X d → ℝ, tsupport b = Metric.closedBall 0 2 ∧
        ∀ ε x, g ε x = ∫ y, b y • f (x - ε • y) := /-impl-/ by
  let b : ContDiffBump (0 : X d) := ⟨1, 2, one_pos, by norm_num⟩
  refine ⟨fun ε x => ∫ y, b.normed volume y • f (x - ε • y), ?_, ?_, ?_,
    _, b.tsupport_normed_eq, fun _ _ => rfl⟩
  · refine contDiff_integral_aux ?_ (b.hasCompactSupport_normed (μ := volume)) ?_
    · exact (b.contDiff_normed.comp contDiff_snd).smul
        (hf.comp (contDiff_fst.snd.sub (contDiff_fst.fst.smul contDiff_snd)))
    · intro p y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · ext x
    simp only [zero_smul, sub_zero, integral_smul_const, b.integral_normed, one_smul]
  · intro ε hε
    -- Rewrite as a rescaling of (b * (rescaled f)), avoiding any
    -- change of variables.
    have hi : LocallyIntegrable (fun x => f (ε • x)) volume :=
      (hf.continuous.comp ((continuous_const (y := ε)).smul continuous_id)).locallyIntegrable
    have h := (b.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (n := ⊤)
      (ContinuousLinearMap.lsmul ℝ ℝ) b.contDiff_normed hi
    have h' : ContDiff ℝ ∞ (fun x : X d => ∫ y, b.normed volume y • f (ε • (ε⁻¹ • x - y))) :=
      h.comp ((contDiff_const (c := ε⁻¹)).smul contDiff_id)
    simpa only [smul_sub, smul_inv_smul₀ hε] using h'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc
