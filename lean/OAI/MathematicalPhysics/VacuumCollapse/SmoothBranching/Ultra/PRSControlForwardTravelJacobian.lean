module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeMajor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Pulling an L² envelope across coordinates

For pointwise reasoning with the `Major` calculus. The amplitude absorbs
exactly a square-root absolute Jacobian. We do not need neighborhood
margins or lower bounds uniformly on a set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Grow

open Filter Gauge MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma det_jacmat (f : (ι → ℝ) → (ι → ℝ)) (x : (ι → ℝ)) : (fderiv ℝ f x).det = (jacmat f x).det := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix']
  congr 1

structure JacRegular (f : (ι → ℝ) → (ι → ℝ)) (s : Set (ι → ℝ)) : Prop where
  meas : MeasurableSet s
  inj : Set.InjOn f s
  diff : ∀ x ∈ s, DifferentiableAt ℝ f x
  ne : ∀ x ∈ s, (jacmat f x).det ≠ 0

namespace JacRegular

variable {f : (ι → ℝ) → (ι → ℝ)} {s : Set (ι → ℝ)} (h : JacRegular f s)

private def pull (f : (ι → ℝ) → (ι → ℝ)) (u : (ι → ℝ) → ℝ) (x : (ι → ℝ)) : ℝ :=
  |(jacmat f x).det| * u (f x)

include h

private lemma deriv : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x :=
  fun _ hx => (h.diff _ hx).hasFDerivAt.hasFDerivWithinAt

private lemma integral_map (u : (ι → ℝ) → ℝ) :
    ∫ x in s, pull f u x = ∫ y in f '' s, u y := by
  simpa only [det_jacmat] using!
    (integral_image_eq_integral_abs_det_fderiv_smul volume h.meas h.deriv h.inj u).symm

private lemma integrable_map {u : (ι → ℝ) → ℝ} (hu : Integrable u volume) :
    IntegrableOn (pull f u) s volume := by
  simpa only [det_jacmat] using!
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume h.meas h.deriv h.inj u).mp
      hu.integrableOn

lemma ae {p : (ι → ℝ) → Prop} (hp : ∀ᵐ y ∂volume, p y) :
    ∀ᵐ x ∂(volume.restrict s), p (f x) := by
  classical
  let u := fun y => if p y then (0:ℝ) else 1
  have e : u =ᵐ[volume] 0 := hp.mono fun _ t => ite_eq_left t
  have hu : Integrable u volume := (integrable_zero _ _ _).congr e.symm
  have k : pull f u =ᵐ[volume.restrict s] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (h.integrable_map hu)).mp ?_
    · exact .of_forall fun x => mul_nonneg (abs_nonneg _) (by unfold u; split <;> norm_num)
    · rw [h.integral_map, integral_congr_ae (ae_restrict_of_ae e)]
      simp
  filter_upwards [k, ae_restrict_mem h.meas] with x t hx
  by_contra b
  simp [pull, u, b, h.ne x hx] at t

private lemma l₁ {u : (ι → ℝ) → ℝ} (hu : L1 volume u 1) :
    L1 (volume.restrict s) (pull f u) 1 := by
  obtain ⟨hr, w, hw, m, l⟩ := hu
  simp only [OneTwo.pow_one] at m l
  refine ⟨hr, pull f w, h.integrable_map hw, ?_, ?_⟩
  · refine (h.ae m).mono fun x hx => ?_
    rw [pull, OneTwo.pow_one, norm_mul]
    simpa [pull] using mul_le_mul_of_nonneg_left hx (abs_nonneg (jacmat f x).det)
  · rw [h.integral_map, OneTwo.pow_one]
    exact le_trans (setIntegral_le_integral hw (m.mono fun _ e => (norm_nonneg _).trans e)) l

end JacRegular

open JacRegular

/-- Pull an L² envelope statement through any regular chart. -/
theorem Major.jacobian {P : Hy (ι → ℝ) → Hy ℝ → Prop}
    {f : Hy ((ι → ℝ) → ι → ℝ)} {s : Hy (Set (ι → ℝ))}
    (m : Major volume P) (h : Ev (JacRegular f s)) :
    Major volume fun x M => Ev (x ∈ s) → P (f x) (M / √|(jacmat f x).det|) := by
  apply (Major.restrict_iff (h.mono fun k => k.meas)).mp
  obtain ⟨a,w,ha,hw,t⟩ := m
  refine ⟨fun x => x ∈ s ∧ a (f x), pull f w, ?_, ?_, ?_⟩
  · filter_upwards [h,ha] with _ k u
    exact (ae_restrict_mem k.meas).and (k.ae u)
  · filter_upwards [h,hw] with _ k u using k.l₁ u
  · intro x A e p le
    have n : Ev ((jacmat f x).det ≠ 0) := by
      filter_upwards [e,h] with _ u k using k.ne _ u.1
    unfold JacRegular.pull at le
    exact t _ _ e.right (by ugrow [p]) (by ugrow [n,le])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
