module
public import OAI.NumberTheory.BSD.C05.Gauss.Frame
public import OAI.NumberTheory.BSD.C05.Gauss.Rotate

/-!
# Frame laws

A column combination has law base white, scaled by the Euclidean
coefficient lengths of each half. It is independent of other column
combinations orthogonal on each half.
-/

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
/-! ### Second moments of independent sums -/

namespace OAI.NumberTheory.BSD

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

section prod

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]

theorem av_bilin_prod {μ : Measure X} {ν : Measure Y} [Tame μ] [Tame ν]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (f : X → U) (g : Y → V)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    av (μ.prod ν) (fun z => B (f z.1) (g z.2)) = B (av μ f) (av ν g) := by
  rw [av_fubini _]
  simp_rw [fun x => av_lm ν (B (f x)) g]
  rw [av_lm₂]

theorem av_bilin_add_prod
    {μ : Measure X} {ν : Measure Y} [Tame μ] [Tame ν]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W)
    (f : X → U) (g : Y → U) (f' : X → V) (g' : Y → V)
    (hf₀ : av μ f = 0) (hg₀ : av ν g = 0)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop)
    (hf' : Slow f' := by fun_prop) (hg' : Slow g' := by fun_prop) :
    av (μ.prod ν) (fun z => B (f z.1 + g z.2) (f' z.1 + g' z.2)) =
      av μ (fun x => B (f x) (f' x)) + av ν (fun y => B (g y) (g' y)) := by
  have aux : av (μ.prod ν) (fun z => B (g z.2) (f' z.1)) = B (av ν g) (av μ f') :=
    av_bilin_prod B.flip f' g hf' hg
  simp only [map_add, LinearMap.add_apply, av_add]
  rw [aux, av_bilin_prod B f g' hf hg', hf₀, hg₀,
    av_comp measurePreserving_fst (fun x => B (f x) (f' x)),
    av_comp measurePreserving_snd (fun y => B (g y) (g' y))]
  simp

end prod

/-- Expected bilinear form applied to two sums; cross terms vanish if first family centered. -/
theorem av_bilin_sum_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, Tame (μ i)]
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W)
    (f : ∀ i, X i → U) (g : ∀ i, X i → V)
    (hf₀ : ∀ i, av (μ i) (f i) = 0)
    (hf : ∀ i, Slow (f i) := by fun_prop) (hg : ∀ i, Slow (g i) := by fun_prop) :
    av (Measure.pi μ) (fun x => B (∑ i, f i (x i)) (∑ i, g i (x i))) =
      ∑ i, av (μ i) (fun xi => B (f i xi) (g i xi)) := by
  simp only [map_sum, LinearMap.sum_apply, av_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · exact av_comp (measurePreserving_eval μ i) (fun xi => B (f i xi) (g i xi))
  · intro j _ hji
    rw [av_comp (mp_pi_pair μ hji) (fun z => B (f j z.1) (g i z.2)),
      av_bilin_prod B (f j) (g i), hf₀ j]
    simp
  · simp

theorem av_norm_sum_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, Tame (μ i)]
    (f : ∀ i, X i → E) (hf₀ : ∀ i, av (μ i) (f i) = 0)
    (hf : ∀ i, Slow (f i) := by fun_prop) :
    av (Measure.pi μ) (fun x => ‖∑ i, f i (x i)‖ ^ 2) =
      ∑ i, av (μ i) (fun xi => ‖f i xi‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq]
  exact av_bilin_sum_pi μ (innerₗ E) f f hf₀ hf hf

end OAI.NumberTheory.BSD

/-! ### Laws of frames -/

namespace OAI.NumberTheory.BSD.GFrame

variable {ι : Type*} {m : ℕ}

/-- `run` as a linear map in the frame argument. -/
@[expose] def runAt (ι : Type*) (s : Pair (Fin m)) : Frame ι m →ₗ[ℝ] Pair ι where
  toFun F := run F s
  map_add' := by simp [run_def, smul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    simp [run_def, Finset.smul_sum, smul_comm _ c]

theorem runAt_apply (F : Frame ι m) (s : Pair (Fin m)) : runAt ι s F = run F s := rfl

@[fun_prop] theorem slow_run [Fintype ι] {X : Type*} [PseudoMetricSpace X]
    {f : X → Frame ι m} {s : X → Pair (Fin m)}
    (hf : Slow f) (hs : Slow s) : Slow (fun x => run (f x) (s x)) := by
  simp only [run_def]
  fun_prop

@[fun_prop] theorem continuous_run {X : Type*} [TopologicalSpace X]
    {f : X → Frame ι m} {s : X → Pair (Fin m)}
    (hf : Continuous f) (hs : Continuous s) : Continuous (fun x => run (f x) (s x)) := by
  simp only [run_def]
  fun_prop

@[expose] def scalePair (ι : Type*) (a b : ℝ) : Pair ι →ₗ[ℝ] Pair ι :=
  (a • LinearMap.id).prodMap (b • LinearMap.id)

theorem scalePair_apply (a b : ℝ) (x : Pair ι) :
    scalePair ι a b x = (a • x.1, b • x.2) := rfl

theorem run_sum (F : Frame ι m) (s : Pair (Fin m)) :
    run F s = ∑ i, scalePair ι (s.1 i) (s.2 i) (F i) := by
  apply Prod.ext <;> simp [run_def, Prod.fst_sum, Prod.snd_sum, scalePair_apply]

variable [Fintype ι]

-- Cache steps to avoid hitting synthInstance.maxSize in iterated products.
set_option synthInstance.maxSize 512

instance (priority := 1100) : Tame (white ι) := inferInstance
instance (priority := 1100) : IsGaussian (base ι) := inferInstance
instance (priority := 1100) : Tame (base ι) := inferInstance
instance (priority := 1100) : Centered (base ι) := inferInstance
instance (priority := 1100) : IsGaussian (cols ι m) := inferInstance
instance (priority := 1100) : Tame (cols ι m) := inferInstance
instance (priority := 1100) : Centered (cols ι m) := inferInstance

section bilin

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private theorem scalePair_cov (a b c d : ℝ) (B : Pair ι →ₗ[ℝ] Pair ι →ₗ[ℝ] W) :
    av (base ι) (fun x => B (scalePair ι a b x) (scalePair ι c d x)) =
      (a*c) • av (white ι) (fun x => B (x,0) (x,0)) +
      (b*d) • av (white ι) (fun x => B (0,x) (0,x)) := by
  have spl (x y : ℝ) (z : Pair ι) : scalePair ι x y z = x • (z.1,0) + y • (0,z.2) := by
    apply Prod.ext <;> simp [scalePair_apply]
  have hf : av (white ι) (fun x => (a • (x,0) : Pair ι)) = 0 := by
    rw [av_smul, av_prod]
    simp [Centered.av_id]
  have hg : av (white ι) (fun x => (b • (0,x) : Pair ι)) = 0 := by
    rw [av_smul, av_prod]
    simp [Centered.av_id]
  simp only [spl]
  rw [av_bilin_add_prod B _ _ (fun x => c • (x,0)) (fun x => d • (0,x)) hf hg]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, av_smul]
  simp [mul_comm]

theorem run_cov (s t : Pair (Fin m)) (B : Pair ι →ₗ[ℝ] Pair ι →ₗ[ℝ] W) :
    av (cols ι m) (fun F => B (run F s) (run F t)) =
      dotProduct s.1 t.1 • av (white ι) (fun x => B (x,0) (x,0)) +
      dotProduct s.2 t.2 • av (white ι) (fun x => B (0,x) (0,x)) := by
  simp only [run_sum]
  rw [av_bilin_sum_pi (fun _ : Fin m => base ι) B
    (fun i => scalePair ι (s.1 i) (s.2 i)) (fun i => scalePair ι (t.1 i) (t.2 i))
    (fun i => Centered.linear _ _)]
  simp only [scalePair_cov, Finset.sum_add_distrib, dotProduct, Finset.sum_smul]

end bilin

theorem run_cov_dual (s t : Pair (Fin m)) (l r : Pair ι →ₗ[ℝ] ℝ) :
    av (cols ι m) (fun F => l (run F s) * r (run F t)) =
      dotProduct s.1 t.1 * av (white ι) (fun x => l (x,0) * r (x,0)) +
      dotProduct s.2 t.2 * av (white ι) (fun x => l (0,x) * r (0,x)) :=
  run_cov s t ((LinearMap.mul ℝ ℝ).compl₁₂ l r)

variable (ι)

theorem run_scaled (s : Pair (Fin m)) {a b : ℝ}
    (ha : dotProduct s.1 s.1 = a^2) (hb : dotProduct s.2 s.2 = b^2) :
    IdentDistrib (fun F => run F s) (fun x => (a • x.1, b • x.2))
      (cols ι m) (base ι) := by
  refine gaussian_identDistrib (μ := cols ι m) (ν := base ι) (runAt ι s)
    (scalePair ι a b) ?_
  intro l
  simp only [runAt_apply, sq, run_cov_dual, ha, hb]
  exact (scalePair_cov a b a b ((LinearMap.mul ℝ ℝ).compl₁₂ l l)).symm

theorem run_law (s : Pair (Fin m)) :
    IdentDistrib (fun F => run F s)
      (fun x => (√(dotProduct s.1 s.1) • x.1, √(dotProduct s.2 s.2) • x.2))
      (cols ι m) (base ι) :=
  run_scaled ι s (Real.sq_sqrt (dotProduct_star_self_nonneg s.1)).symm
    (Real.sq_sqrt (dotProduct_star_self_nonneg s.2)).symm

theorem run_scaled_same (s : Pair (Fin m)) {c : ℝ}
    (h₁ : dotProduct s.1 s.1 = c^2) (h₂ : dotProduct s.2 s.2 = c^2) :
    IdentDistrib (fun F => run F s) (fun x => c • x) (cols ι m) (base ι) :=
  run_scaled ι s h₁ h₂

theorem mp_run (s : Pair (Fin m))
    (h₁ : dotProduct s.1 s.1 = 1) (h₂ : dotProduct s.2 s.2 = 1) :
    MeasurePreserving (fun F => run F s) (cols ι m) (base ι) := by
  have h := run_scaled_same ι s (c := 1) (by simpa) (by simpa)
  refine ⟨(slow_run Slow.id (Slow.const s)).measurable, h.map_eq.trans ?_⟩
  simp

theorem indep_run (s t : Pair (Fin m))
    (h₁ : dotProduct s.1 t.1 = 0) (h₂ : dotProduct s.2 t.2 = 0) :
    IndepFun (fun F => run F s) (fun F => run F t) (cols ι m) := by
  refine gaussian_indep (μ := cols ι m) (runAt ι s) (runAt ι t) ?_
  intro l r
  simp [runAt_apply, run_cov_dual, h₁, h₂]

private theorem expand_pi {κ U : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup U] [Module ℝ U] (r : (κ → U) →ₗ[ℝ] ℝ) (x : κ → U) :
    r x = ∑ i, (r.comp (LinearMap.single ℝ _ i)) (x i) := by
  simp [← map_sum, Finset.univ_sum_single]

theorem indep_run_family {κ : Type*} [Fintype κ] (s : Pair (Fin m)) (t : κ → Pair (Fin m))
    (h₁ : ∀ i, dotProduct s.1 (t i).1 = 0) (h₂ : ∀ i, dotProduct s.2 (t i).2 = 0) :
    IndepFun (fun F => run F s) (fun F i => run F (t i)) (cols ι m) := by
  classical
  refine gaussian_indep (μ := cols ι m) (runAt ι s) (LinearMap.pi (fun i => runAt ι (t i))) ?_
  intro l r
  simp only [expand_pi r, LinearMap.pi_apply, runAt_apply, Finset.mul_sum, av_sum]
  simp only [run_cov_dual, h₁, h₂, zero_mul, add_zero, Finset.sum_const_zero]

/-- Families of column combinations have identical joint law if the two
Gram matrices agree (one in each half). -/
theorem identDistrib_runs {κ : Type*} [Fintype κ] {n : ℕ}
    (s : κ → Pair (Fin m)) (t : κ → Pair (Fin n))
    (h₁ : ∀ i j, dotProduct (s i).1 (s j).1 = dotProduct (t i).1 (t j).1)
    (h₂ : ∀ i j, dotProduct (s i).2 (s j).2 = dotProduct (t i).2 (t j).2) :
    IdentDistrib (fun F i => run F (s i)) (fun F i => run F (t i)) (cols ι m) (cols ι n) := by
  classical
  refine gaussian_identDistrib (μ := cols ι m) (ν := cols ι n)
    (LinearMap.pi (fun i => runAt ι (s i))) (LinearMap.pi (fun i => runAt ι (t i))) ?_
  intro l
  simp only [expand_pi l, LinearMap.pi_apply, runAt_apply, sq,
    Finset.mul_sum, Finset.sum_mul, av_sum, run_cov_dual, h₁, h₂]

end OAI.NumberTheory.BSD.GFrame
