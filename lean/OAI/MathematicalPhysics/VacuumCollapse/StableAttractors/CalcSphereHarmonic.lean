module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereKernelDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereEigen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Harm

-- internal

/-!
# Spherical harmonic analysis

We use polynomial approximation kernels `Harm.kernel n`. Their angular
Laplacian gives a triangular recurrence in n. This splits each kernel
into eigenfunctions, and determines every eigenfunction from one of its
kernel averages. Consequences include finite interpolation, homogeneous
harmonic extension, and completeness.

This file is the interface to `Kernel`; also see `Eigen` for basic
results. In sphere dimensions 1–3 we also provide an elementary
Sobolev estimate by the same kernels.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open MeasureTheory Filter Topology

variable {d l m : ℕ} {x : X d}

namespace Harm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : X d → E}

lemma mean_tendsto (hx : x ∈ shell d) (hf : ContinuousOn f (shell d)) :
    Tendsto (fun n => mean n f x) atTop (𝓝 (f x)) := /-impl-/
  mean_limit hx hf

lemma mean_reproduce (hd : 2 ≤ d) (hx : x ∈ shell d) (hf : IsAngEig l f)
    {n : ℕ} (hl : l ≤ n) :
    boost d l n • mean n f x = f x := /-impl-/
  reproduce hd hx hf hl

lemma zero_of_orthogonal (hd : 2 ≤ d) (hf : ContinuousOn f (shell d))
    (ho : ∀ (l : ℕ) (g : X d → ℝ), IsAngEig l g → ∫ y, g y • f y ∂(area d) = 0)
    (hx : x ∈ shell d) : f x = 0 := /-impl-/
  completeness hd hf ho hx

/-- Finite interpolation on a harmonic mode, valid also for purely
algebraic target spaces. -/
theorem exists_samples (hd : 2 ≤ d) (l : ℕ) :
    ∃ (n : ℕ) (x : Fin n → X d) (g : Fin n → X d → ℝ),
      (∀ i, x i ∈ shell d) ∧ (∀ i, IsAngEig l (g i)) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {f : X d → V}, IsHarm l f →
        ∀ y ∈ shell d, ∑ i, g i y • f (x i) = f y := /-impl-/
  samples hd l

/-- A Sobolev estimate in sphere dimensions up to three.
Telescope consecutive means; their difference is bounded by
the L² norm of the angular Laplacian times a summable power. -/
theorem sobolev (hd : 2 ≤ d) (hd' : d ≤ 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        {f : X d → V}, COn 2 f (shell d) →
        ∀ x ∈ shell d, ‖f x‖ ^ 2 ≤ C * ∫ y, ‖f y‖ ^ 2 + ‖angLap f y‖ ^ 2 ∂(area d) := /-impl-/
  kernel_sobolev hd hd'

end Harm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X d → E}

-- begin internal

private lemma IsHarm.extension (hf : IsHarm l f) (hd : 2 ≤ d) :
    ∃ g, IsAngEig l g ∧ Set.EqOn g f (shell d) := by
  obtain ⟨_, x, g, _, ge, h⟩ := Harm.exists_samples hd l
  exact ⟨_, IsAngEig.sum fun i _ => (ge i).smul_right (f (x i)), fun _ hy => h hf _ hy⟩

-- end internal

lemma IsHarm.eigen (hf : IsHarm l f) (hd : 2 ≤ d) (hr : COn 2 f (shell d)) :
    IsAngEig l f := /-impl-/ by
  obtain ⟨_, e, h⟩ := hf.extension hd
  exact e.congr h hr

lemma IsHarm.continuousOn (hf : IsHarm l f) (hd : 2 ≤ d) :
    ContinuousOn f (shell d) := /-impl-/ by
  obtain ⟨_, e, h⟩ := hf.extension hd
  exact e.continuousOn.congr h.symm

lemma solidExt_smooth (l : ℕ) (hf : ContinuousOn f (shell d)) :
    ContDiff ℝ ⊤ (solidExt l f) := /-impl-/
  Harm.smooth_solid l hf

lemma solidExt_scale (l : ℕ) (f : X d → E) (r : ℝ) (x : X d) :
    solidExt l f (r • x) = r ^ l • solidExt l f x := /-impl-/ by
  simp only [solidExt, smul_dotProduct, smul_eq_mul, mul_pow, mul_smul, integral_smul]
  rw [smul_comm _ (r^l), smul_comm _ (r^l)]

variable [CompleteSpace E]

lemma IsHarm.solid_eq (hf : IsHarm l f) (hd : 2 ≤ d) (hx : x ∈ shell d) :
    solidExt l f x = f x := /-impl-/ by
  obtain ⟨g, e, h⟩ := hf.extension hd
  rw [← h hx, ← Harm.eig_solid_eq hd hx e, solidExt, solidExt]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_area d] with y hy
  rw [h hy]

/-- The solid extension is harmonic. Euler homogeneity and the
trace formula for angLap give the result away from zero, which
suffices by continuity. -/
lemma IsHarm.solid_lap (hf : IsHarm l f) (hd : 2 ≤ d) (x : X d) :
    ∑ i, pd i (pd i (solidExt l f)) x = 0 := /-impl-/ by
  let g := solidExt l f
  have gs (y) : CAt 2 g y :=
    (solidExt_smooth l (hf.continuousOn hd)).contDiffAt.of_le le_top
  have eig : IsAngEig l g :=
    (hf.congr (fun _ h => (hf.solid_eq hd h).symm)).eigen hd (fun y _ => gs y)
  have hom (r : ℝ) (y) : g (r • y) = r^l • g y := solidExt_scale ..
  have euler (y) : fderiv ℝ g y y = (l : ℝ) • g y := by
    have h := deriv_ray (r := 1) (x := y) ((gs _).diff (by decide))
    simp only [hom, one_smul] at h
    rw [← h, deriv_smul_const (by fun_prop)]
    simp
  have euler₂ (y) : fderiv ℝ (fderiv ℝ g) y y y = ((l : ℝ)^2-l) • g y := by
    have h := fderiv_eval ((gs y).fderiv_c le_rfl).diff1
      (f := fun y => y) differentiableAt_id y
    simp only [euler, fderiv_fun_id, ContinuousLinearMap.id_apply,
      fderiv_fun_const_smul ((gs y).diff (by decide)), smul_apply] at h
    rw [eq_sub_iff_add_eq.mpr h.symm, sub_smul, sq, mul_smul]
  have lap (y : X d) (hy : y ≠ 0) : ∑ i, pd i (pd i g) y = 0 := by
    have a : angLap g y = (-angEig d l) • g y := by
      rw [← len_smul_ang y, ← angLap_scale _ (gs _), funext (hom (len y)),
        angLap_const_smul _ (gs _), eig.lap _ (ang_mem hy), hom, smul_comm]
    rw [angLap_eq (gs y), euler, euler₂, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at a
    have z : len y ^ 2 • (∑ i, pd i (pd i g) y) = 0 := by
      rw [a]; unfold angEig; module
    exact (smul_eq_zero.mp z).resolve_left (pow_ne_zero _ (len_pos.mpr hy).ne')
  have : NeZero d := ⟨by omega⟩
  have h : Continuous (fun x => ∑ i, pd i (pd i g) x) :=
    continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.mpr fun y =>
      (((gs y).pd i le_rfl).pd i (l := 0) le_rfl).continuousAt
  have eqOn : Set.EqOn (fun x => ∑ i, pd i (pd i g) x) (fun _ => 0) {0}ᶜ := fun _ => lap _
  exact eqOn.closure h continuous_const (dense_compl_singleton _ x)

lemma IsHarm.parity (hf : IsHarm l f) (hd : 2 ≤ d) (hx : x ∈ shell d) :
    f (-x) = (-1 : ℝ) ^ l • f x := /-impl-/ by
  simpa only [neg_one_smul, hf.solid_eq hd hx, hf.solid_eq hd (neg_mem_shell.mpr hx)] using
    solidExt_scale l f (-1) x

lemma IsHarm.smooth_ang (hf : IsHarm l f) (hd : 2 ≤ d) (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y => f (ang y)) x := /-impl-/ by
  refine ((solidExt_smooth l (hf.continuousOn hd)).contDiffAt.comp x
    (contDiffAt_ang hx)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (hf.solid_eq hd (ang_mem hy)).symm

omit [CompleteSpace E] in
lemma IsHarm.orthogonal (hf : IsHarm l f) (hd : 2 ≤ d)
    {g : X d → ℝ} (hg : IsHarm m g) (h : l ≠ m) :
    ∫ x, g x • f x ∂(area d) = 0 := /-impl-/ by
  obtain ⟨f', ef, a⟩ := hf.extension hd
  obtain ⟨g', eg, b⟩ := hg.extension hd
  refine (integral_congr_ae ?_).trans (Harm.eig_pair_zero hd eg ef (Ne.symm h))
  filter_upwards [ae_area d] with y hy
  rw [a hy, b hy]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
