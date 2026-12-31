module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.AnalyticEquations
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Working in analytic coordinates

Elementary calculus of the chart notions used in the statements of
Lemma 7.6 and Theorem 7.7. In particular, composing with an analytic
map of dense derivative preserves submersiveness into a finite
dimensional manifold. Level sets are analytic submanifolds.
-/

open scoped OAI.Analysis.NormEstimates

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Filter Function Set Topology

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {s : Set X} {t : Set Y} {u : Set Z}
  {f : X → Y} {x : X}

namespace GermIso

variable {f' : Y → X} (hf : GermIso s t f f' x)
include hf

theorem left_eq : f' (f x) = x := (hf.left.self_of_nhds hf.mem).2

theorem symm : GermIso t s f' f (f x) where
  mem := (hf.left.self_of_nhds hf.mem).1
  analytic := hf.analytic_inv
  analytic_inv := hf.left_eq.symm ▸ hf.analytic
  left := hf.right
  right := by rw [hf.left_eq]; exact hf.left

theorem trans {g : Y → Z} {g' : Z → Y}
    (hg : GermIso t u g g' (f x)) : GermIso s u (g ∘ f) (f' ∘ g') x where
  mem := hf.mem
  analytic := hg.analytic.comp hf.analytic
  analytic_inv := hf.analytic_inv.comp_of_eq hg.analytic_inv hg.left_eq
  left := by
    filter_upwards [hf.left, hf.analytic.continuousAt.eventually hg.left] with _ he hd h
    exact ⟨(hd (he h).1).1, by simp [(hd (he h).1).2, (he h).2]⟩
  right := by
    have c : Tendsto g' (𝓝 (g (f x))) (𝓝 (f x)) := by
      simpa [ContinuousAt, hg.left_eq] using hg.analytic_inv.continuousAt
    filter_upwards [hg.right, c.eventually hf.right] with _ he hd h
    exact ⟨(hd (he h).1).1, by simp [(hd (he h).1).2, (he h).2]⟩

theorem eventually [CompleteSpace X] [CompleteSpace Y] :
    ∀ᶠ z in 𝓝 x, z ∈ s → GermIso s t f f' z := by
  have c := hf.analytic.continuousAt
  filter_upwards [hf.analytic.eventually_analyticAt,
    c.eventually hf.analytic_inv.eventually_analyticAt, hf.left.eventually_nhds,
    c.eventually hf.right.eventually_nhds] with _ h₁ h₂ h₃ h₄ h
  exact ⟨h, h₁, h₂, h₃, h₄⟩

end GermIso

namespace SubmersiveAt

variable {n : ℕ}

theorem of_surjective [FiniteDimensional ℝ Y] (hn : Module.finrank ℝ Y = n)
    (hf : AnalyticAt ℝ f x) (hd : Surjective (fderiv ℝ f x)) :
    SubmersiveAt n univ f x where
  analytic := hf
  lands := .of_forall (fun _ => trivial)
  chart := by
    refine ⟨Y, _, _, inferInstance, id, id, hn, ?_, hd⟩
    exact ⟨trivial, analyticAt_id, analyticAt_id, by simp, by simp⟩

variable (hf : SubmersiveAt n t f x)
include hf

theorem congr {g : X → Y} (h : f =ᶠ[𝓝 x] g) : SubmersiveAt n t g x where
  analytic := hf.analytic.congr h
  lands := (h.and hf.lands).mono fun _ h => h.1 ▸ h.2
  chart := by
    obtain ⟨W, _, _, _, c, d, hn, hg, hs⟩ := hf.chart
    rw [(h.fun_comp c).fderiv_eq] at hs
    exact ⟨W, _, _, inferInstance, c, d, hn, h.eq_of_nhds ▸ hg, hs⟩

theorem post {g : Y → Z} {g' : Z → Y}
    (hg : GermIso t u g g' (f x)) : SubmersiveAt n u (g ∘ f) x where
  analytic := hg.analytic.comp hf.analytic
  lands := by
    filter_upwards [hf.lands, hf.analytic.continuousAt.eventually hg.left] with _ h h'
    exact (h' h).1
  chart := by
    obtain ⟨W, _, _, _, c, d, hn, hc, hs⟩ := hf.chart
    refine ⟨W, _, _, inferInstance, c ∘ g', g ∘ d, hn,
      hg.symm.trans (by rwa [hg.left_eq]), ?_⟩
    have h : g' ∘ g ∘ f =ᶠ[𝓝 x] f := by
      filter_upwards [hf.lands, hf.analytic.continuousAt.eventually hg.left] with _ h h'
      exact (h' h).2
    rwa [← (h.fun_comp c).fderiv_eq] at hs

theorem eventually [CompleteSpace Y] :
    ∀ᶠ z in 𝓝 x, SubmersiveAt n t f z := by
  obtain ⟨W, _, _, _, c, d, hn, hg, hs⟩ := hf.chart
  filter_upwards [hf.analytic.eventually_analyticAt, hf.lands.eventually_nhds,
    hf.analytic.continuousAt.eventually hg.eventually,
    Basin.eventually_surjective (hg.analytic.comp hf.analytic).fderiv.continuousAt hs]
      with _ ha hl hc hs
  exact ⟨ha, hl, W, _, _, inferInstance, c, d, hn, hc hl.self_of_nhds, hs⟩

/-- Images of neighborhoods are relative neighborhoods in the target. -/
theorem local_onto [CompleteSpace X] {U : Set X} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝[t] (f x), ∃ z ∈ U, f z = y := by
  obtain ⟨W, _, _, _, c, d, _, hg, hs⟩ := hf.chart
  have image : ∀ᶠ w in 𝓝 ((c ∘ f) x), d w ∈ f '' U := by
    rw [← (hg.analytic.comp hf.analytic).hasStrictFDerivAt.map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr hs), eventually_map]
    filter_upwards [hU, hf.lands, hf.analytic.continuousAt.eventually hg.left]
      with z hz ht he using ⟨z, hz, (he ht).2.symm⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hg.left, hg.analytic.continuousAt.eventually image] with y he hy h
  exact (he h).2 ▸ hy

omit hf

/-- Precompose by an analytic map of dense derivative. -/
theorem pre {g : Z → X} {z : Z} (hf : SubmersiveAt n t f (g z))
    (ha : AnalyticAt ℝ g z) (hd : DenseRange (fderiv ℝ g z)) :
    SubmersiveAt n t (f ∘ g) z where
  analytic := hf.analytic.comp ha
  lands := ha.continuousAt.eventually hf.lands
  chart := by
    obtain ⟨W, _, _, _, c, d, hn, hg, hs⟩ := hf.chart
    refine ⟨W, _, _, inferInstance, c, d, hn, hg, ?_⟩
    rw [← comp_assoc, fderiv_comp z (hg.analytic.comp hf.analytic).differentiableAt
      ha.differentiableAt]
    exact Basin.surjective_comp_dense hs hd

/-- Source coordinates in which the map is its linear part up to translation.
This applies, in particular, to an analytic submersion in target coordinates. -/
theorem straighten [CompleteSpace X] [FiniteDimensional ℝ Y]
    (ha : AnalyticAt ℝ f x) (hs : Surjective (fderiv ℝ f x)) :
    ∃ c d : X → X, c x = 0 ∧ GermIso univ univ c d x ∧
      ∀ z, fderiv ℝ f x (c z) = f z - f x := by
  obtain ⟨i, hi⟩ :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  let L := fderiv ℝ f x
  let c (z) := z - x + i (f z - f x - L (z - x))
  have hc : AnalyticAt ℝ c x := by
    have h : AnalyticAt ℝ (fun y => y - x) x := by fun_prop
    exact h.add ((i.analyticAt _).comp ((ha.sub analyticAt_const).sub ((L.analyticAt _).comp h)))
  have hd : HasStrictFDerivAt c (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap x := by
    have h := (hasStrictFDerivAt_id (𝕜 := ℝ) x).sub_const x
    apply (h.add (i.hasStrictFDerivAt.comp x
      ((ha.hasStrictFDerivAt.sub_const (f x)).sub (L.hasStrictFDerivAt.comp x h)))).congr_fderiv
    simp [L]
  refine ⟨c, hd.localInverse c _ x, by simp [c], ?_, ?_⟩
  · refine ⟨trivial, hc, ?_, ?_, ?_⟩
    · exact (hc.contDiffAt.to_localInverse hd.hasFDerivAt (by simp)).analyticAt
    · exact hd.eventually_left_inverse.mono fun _ e _ => ⟨trivial, e⟩
    · exact hd.eventually_right_inverse.mono fun _ e _ => ⟨trivial, e⟩
  · intro z
    unfold c
    rw [map_add, hi, add_sub_cancel]

theorem fiber [CompleteSpace X] (ho : IsOpen s) (h : ∀ x ∈ s, SubmersiveAt n t f x) (y : Y) :
    IsAnalyticCodim n {x ∈ s | f x = y} := by
  rintro x ⟨hx, rfl⟩
  obtain ⟨ha, hl, W, _, _, _, c, d, hn, hg, hs⟩ := h x hx
  obtain ⟨a, b, ha₀, ch, eq⟩ := straighten (hg.analytic.comp ha) hs
  refine ⟨W, _, _, inferInstance, _, a, b, hn, hs, ha₀, ch, ?_⟩
  filter_upwards [ho.mem_nhds hx, hl, ha.continuousAt.eventually hg.left] with _ hz hf hm
  rw [eq, sub_eq_zero]
  refine ⟨fun h => congrArg c h.2, fun h => ⟨hz, ?_⟩⟩
  rw [← (hm hf).2, ← hg.left_eq]
  exact congrArg d h

end SubmersiveAt
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
