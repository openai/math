module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Solving analytic equations

Repackage mathlib's implicit function theorem using the separate
partial derivatives; preservation of surjectivity.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Filter Function Topology

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem invertible_of_bijective [CompleteSpace Y] [CompleteSpace Z]
    {L : Y →L[ℝ] Z} (h : Bijective L) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2), rfl⟩

theorem partial_left {F : X × Y → Z} {x : X} {y : Y} (ha : AnalyticAt ℝ F (x, y)) :
    fderiv ℝ (fun t => F (t, y)) x =
      (fderiv ℝ F (x, y)).comp (.inl ℝ X Y) :=
  (ha.differentiableAt.hasFDerivAt.comp x (f := fun t => (t, y))
    (hasFDerivAt_prodMk_left x y)).fderiv

theorem analytic_solve [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {F : X × Y → Z} {x : X} {y : Y}
    (ha : AnalyticAt ℝ F (x, y)) (hz : F (x, y) = 0)
    (hi : Bijective (fderiv ℝ (fun z => F (x, z)) y)) :
    ∃ g : X → Y, g x = y ∧ AnalyticAt ℝ g x ∧
      (∀ᶠ t in 𝓝 x, F (t, g t) = 0) ∧
      (∀ᶠ p in 𝓝 (x, y), F p = 0 ↔ g p.1 = p.2) ∧
      fderiv ℝ g x = -((fderiv ℝ (fun z => F (x, z)) y).inverse.comp
        (fderiv ℝ (fun t => F (t, y)) x)) := by
  have c : ContDiffAt ℝ ⊤ F (x, y) := ha.contDiffAt
  have h := ha.differentiableAt.hasFDerivAt
  have hy := (h.comp y (f := fun z => (x, z)) (hasFDerivAt_prodMk_right x y)).fderiv
  simp only [Function.comp_def] at hy
  rw [hy] at hi ⊢
  rw [partial_left ha, ← hz]
  have i := invertible_of_bijective hi
  have ht : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨_, c.implicitFunction_apply_self ht i, (c.contDiffAt_implicitFunction ht i).analyticAt,
    c.eventually_apply_implicitFunction ht i, c.eventually_apply_eq_iff_implicitFunction ht i,
    (c.hasStrictFDerivAt_implicitFunction ht i).hasFDerivAt.fderiv⟩

namespace Basin

open Set
variable [FiniteDimensional ℝ Z]

theorem surjective_comp_dense {p : X →L[ℝ] Z} {j : Y →L[ℝ] X}
    (hp : Surjective p) (hj : DenseRange j) : Surjective (p.comp j) := by
  have hc : IsClosed (range (p.comp j)) := (p.comp j).range.closed_of_finiteDimensional
  intro z
  exact hc.closure_subset (hp.denseRange.comp hj p.continuous z)

theorem eventually_surjective {A : Type*} [TopologicalSpace A]
    {f : A → X →L[ℝ] Z} {x : A} (hc : ContinuousAt f x) (hs : Surjective (f x)) :
    ∀ᶠ y in 𝓝 x, Surjective (f y) := by
  obtain ⟨i, hi⟩ :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  have h : ((f x).comp i).IsInvertible :=
    ⟨.refl ℝ Z, ContinuousLinearMap.ext fun z => (hi z).symm⟩
  have ev : ∀ᶠ y in 𝓝 x, ((f y).comp i).IsInvertible :=
    (hc.clm_comp continuousAt_const) (ContinuousLinearEquiv.isOpen.mem_nhds h)
  exact ev.mono fun _ h => Surjective.of_comp (g := i) h.surjective

theorem eventually_surjective_partial {F : X × Y → Z} {x : X} {y : Y}
    (ha : AnalyticAt ℝ F (x, y)) (hs : Surjective (fderiv ℝ (fun t => F (t, y)) x)) :
    ∀ᶠ p in 𝓝 (x, y), Surjective (fderiv ℝ (fun t => F (t, p.2)) p.1) := by
  rw [partial_left ha] at hs
  filter_upwards [ha.eventually_analyticAt,
    eventually_surjective (ha.fderiv.continuousAt.clm_comp continuousAt_const) hs]
  rintro ⟨u, v⟩ h ht
  rw [partial_left h]
  exact ht

end Basin
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
