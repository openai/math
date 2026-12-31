module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterRot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Data.Set.Finite.List

/-!
# Fourier analysis on S³

Spin n/2 matrix coefficients: Laplacian and normalization; pair
and triple integrals by matrix averaging. Integral convention:
probability; coefficient `hat` uses conjugated spin entry.
* `complete_ae` for Banach-valued L¹ via a simple approximate
  identity (powers of 1+z) and continuous tests.
* The projector outputs factor through `spin`. For complex values
  they are finite sums `synth` with exact coefficient formulas.
  Orthogonality shows the projector laws. Triple products give the
  multiplicative spectral filtration `Through`; we also provide
  finite sampling with weights of the same bandwidth.
* Laplacian characterization, smooth convergence with estimates,
  bounds on derivatives in terms of L¹ norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Matrix hiding mul_inv_rev
open MeasureTheory Filter Set
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise Topology Kronecker

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Spin

/-! ## Differentiation -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : S3 → E}

theorem Qderiv_clm (hf : Cm S3 1 f) (L : E →L[ℝ] F) (i : Fin 3) :
    Qderiv i (fun q => L (f q)) = fun q => L (Qderiv i f q) :=
  funext fun _ => frD_clm frame hf.cmAt L i

theorem Qderivs_clm (hf : Cm S3 ∞ f) (L : E →L[ℝ] F) (w : List (Fin 3)) :
    Qderivs w (fun q => L (f q)) = fun q => L (Qderivs w f q) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Qderivs_cons, Qderivs_cons, ih, Qderiv_clm ((hf.Qderivs w).of_le (by simp))]

theorem lap_clm (hf : Cm S3 2 f) (L : E →L[ℝ] F) :
    lap (fun q => L (f q)) = fun q => L (lap f q) := by
  ext q
  simp only [lap, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Qderiv_clm (hf.of_le (by decide)), Qderiv_clm (hf.frD isDFrame i le_rfl)]

theorem Qderiv_spin (n : ℕ) (i : Fin 3) (q : S3) :
    Qderiv i (spin n) q = gen n i * spin n q := by
  have h := hasDerivAt_spin n (q := fun t => exp (t • (Pi.single i 1 : V 3)) * q)
    (t := 0) (v := Pi.single i 1) (hasDerivAt_exp_mul 0 (Pi.single i 1) q)
  rw [zero_smul, exp_zero, one_mul, axis_single] at h
  exact (hasDerivAt_Qflow_zero (cm_spin n q) i).unique h

theorem Qderivs_spin (n : ℕ) (w : List (Fin 3)) :
    Qderivs w (spin n) = fun q => (w.reverse.map (gen n)).prod * spin n q := by
  induction w with
  | nil => simp [Qderivs_nil]
  | cons i w ih =>
    simp only [Qderivs_cons, ih, List.reverse_cons, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_singleton]
    generalize (w.reverse.map (gen n)).prod = A
    funext q
    rw [Matrix.mul_assoc, ← Qderiv_spin]
    exact congrFun (Qderiv_clm (cm_spin n)
      ((LinearMap.mul ℝ _ A).toContinuousLinearMap) i) q

theorem norm_Qderivs_spin (n : ℕ) (w : List (Fin 3)) (q : S3) (i j : Ix n) :
    ‖Qderivs w (spin n) q i j‖ ≤ (n : ℝ) ^ w.length := by
  rw [Qderivs_spin]
  simpa only [List.length_reverse] using norm_gen_prod_spin_le w.reverse q i j

theorem lap_spin (n : ℕ) (q : S3) :
    lap (spin n) q = (- (n:ℂ)*(n+2)) • spin n q := by
  rw [lap, Finset.sum_apply]
  change (∑ i, Qderivs [i,i] (spin n) q) = _
  simp only [Qderivs_spin, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← Matrix.sum_mul, casimir, smul_mul, one_mul, neg_mul]

/-! ## Integration helpers -/

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem ci {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem map_int [FiniteDimensional ℝ E] [CompleteSpace F] {f : X → E}
    (hf : Continuous f) (L : E → F) (ha : ∀ x y, L (x+y) = L x + L y)
    (hs : ∀ (c : ℝ) x, L (c • x) = c • L x) :
    L (∫ x, f x ∂μ) = ∫ x, L (f x) ∂μ :=
  ((show E →ₗ[ℝ] F from
    ⟨⟨L,ha⟩,hs⟩).toContinuousLinearMap.integral_comp_comm (ci hf)).symm

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {A : X → Matrix I J ℂ}

theorem int_entry (h : Continuous A) (i j) :
    (∫ x, A x ∂μ) i j = ∫ x, A x i j ∂μ :=
  map_int h (fun a => a i j) (fun _ _ => rfl) (fun _ _ => rfl)

theorem int_mul (h : Continuous A) (B : Matrix J K ℂ) :
    (∫ x, A x ∂μ) * B = ∫ x, A x * B ∂μ :=
  map_int h (· * B) (fun _ _ => Matrix.add_mul ..) (fun _ _ => smul_mul ..)

theorem mul_int (h : Continuous A) (B : Matrix K I ℂ) :
    B * (∫ x, A x ∂μ) = ∫ x, B * A x ∂μ :=
  map_int h (B * ·) (Matrix.mul_add B) (fun _ _ => Matrix.mul_smul ..)

theorem trace_int {A : X → Matrix I I ℂ} (h : Continuous A) :
    (∫ x, A x ∂μ).trace = ∫ x, (A x).trace ∂μ :=
  map_int h trace trace_add trace_smul

end

theorem topGroup : IsTopologicalGroup S3 where
  continuous_mul := (cd_mul (k := 0)).continuous
  continuous_inv := (cd_inv (k := 0)).continuous

attribute [local instance] topGroup

theorem int_left (p : S3) (f : S3 → E) :
    ∫ q, f (p*q) ∂prob3 = ∫ q, f q ∂prob3 := by
  exact (prob_mp_mul_left p).integral_comp
    ((continuous_const.mul continuous_id').measurableEmbedding (mul_right_injective p)) f

/-! ## Matrix averaging -/

section

variable {I : Type*} [Fintype I] {D : S3 → Matrix I I ℂ} {k : ℕ}
local notation "Hom" => Matrix I (Ix k) ℂ

/-- Average an operator between two representation spaces.
Here the source has spin k/2. -/
def twirl (D : S3 → Matrix I I ℂ) (X : Matrix I (Ix k) ℂ) : Matrix I (Ix k) ℂ :=
  ∫ q, D q * X * spin k q⁻¹ ∂prob3

private theorem cont_twirl (hd : Continuous D) (X : Hom) :
    Continuous (fun q => D q * X * spin k q⁻¹) :=
  (hd.matrix_mul continuous_const).matrix_mul ((continuous_spin k).comp continuous_inv)

theorem twirl_intertwines (hd : Continuous D) (hm : ∀ p q, D (p*q) = D p * D q)
    (X : Hom) (p : S3) :
    twirl D X * spin k p = D p * twirl D X := by
  rw [twirl, int_mul (cont_twirl hd X), mul_int (cont_twirl hd X), ← int_left p]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [hm, Matrix.mul_assoc, ← spin_mul, mul_inv_rev, inv_mul_cancel_right]
  simp only [Matrix.mul_assoc]

theorem twirl_trace (hd : Continuous D) (X : Hom) (B : Matrix (Ix k) I ℂ)
    (hb : ∀ q, B * D q = spin k q * B) :
    trace (B * twirl D X) = trace (B * X) := by
  rw [twirl, mul_int (cont_twirl hd X), trace_int
    (continuous_const.matrix_mul (cont_twirl hd X))]
  have (q : S3) : trace (B * (D q * X * spin k q⁻¹)) = trace (B * X) := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ B, hb, ← Matrix.mul_assoc, ← spin_mul, inv_mul_cancel, spin_one,
      Matrix.one_mul]
  simp only [this, integral_const, probReal_univ, one_smul]

theorem twirl_single [DecidableEq I] (hd : Continuous D) (i j : Ix k) (a b : I) :
    twirl D (single b j 1 : Hom) a i =
      ∫ q, conj (spin k q i j) * D q a b ∂prob3 := by
  rw [twirl, int_entry (cont_twirl hd _)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [spin_inv, Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [mul_single_apply_same, mul_one, conjTranspose_apply, mul_comm]
    rfl
  · intro l _ hl
    rw [mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]

end

variable {k m n : ℕ}

/-- Orthogonality between matrix coefficients of distinct spins. -/
theorem ortho_ne (hne : k ≠ m) (i j : Ix k) (a b : Ix m) :
    ∫ q, conj (spin k q i j) * spin m q a b ∂prob3 = 0 := by
  rw [← twirl_single (continuous_spin m),
    intertwiner_zero (twirl_intertwines (continuous_spin m) (spin_mul m) _) hne.symm]
  rfl

theorem twirl_spin (k : ℕ) (X : CM (k+1)) :
    twirl (spin k) X = (X.trace / (k + 1)) • 1 := by
  have h := twirl_trace (continuous_spin k) X 1 (fun q => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.one_mul, Matrix.one_mul] at h
  rw [intertwiner_scalar (twirl_intertwines (continuous_spin k) (spin_mul k) X), h]

/-- Schur orthogonality. -/
theorem ortho (k : ℕ) (i j a b : Ix k) :
    ∫ q, conj (spin k q i j) * spin k q a b ∂prob3 =
      if i = a ∧ j = b then (k+1:ℂ)⁻¹ else 0 := by
  rw [← twirl_single (continuous_spin k), twirl_spin, Matrix.smul_apply,
    ← Matrix.one_mul (single b j (1:ℂ)), trace_mul_single]
  simp only [Matrix.one_apply]
  by_cases hi : i = a
  · subst a
    by_cases hj : j = b
    · subst b; simp
    · simp [hj]
  · simp [hi, Ne.symm hi]

/-- Product representation. -/
def biSpin (m n : ℕ) (q : S3) := spin m q ⊗ₖ spin n q

theorem biSpin_mul (m n : ℕ) (p q : S3) :
    biSpin m n (p*q) = biSpin m n p * biSpin m n q := by
  unfold biSpin
  rw [spin_mul, spin_mul, mul_kronecker_mul]

theorem continuous_biSpin (m n : ℕ) : Continuous (biSpin m n) :=
  continuous_matrix fun i j =>
    (continuous_spin_apply m i.1 j.1).mul (continuous_spin_apply n i.2 j.2)

theorem triple_high (h : n + m < k) (i j : Ix k) (a b : Ix m) (c d : Ix n) :
    ∫ q, conj (spin k q i j) * (spin m q a b * spin n q c d) ∂prob3 = 0 := by
  change ∫ q, conj (spin k q i j) * biSpin m n q (a,c) (b,d) ∂prob3 = 0
  rw [← twirl_single (continuous_biSpin m n),
    intertwiner_tensor_high (twirl_intertwines (continuous_biSpin m n) (biSpin_mul m n) _) h]
  rfl

theorem cupH_biSpin (m n : ℕ) (q : S3) :
    (cup m n)ᴴ * biSpin m n q = spin (n+m) q * (cup m n)ᴴ := by
  have h := congrArg conjTranspose (cup_spin m n q⁻¹)
  rw [spin_inv, spin_inv, spin_inv, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_kronecker] at h
  simp only [conjTranspose_conjTranspose] at h
  exact h.symm

theorem twirl_biSpin (m n : ℕ) (X : Matrix (Ix m × Ix n) (Ix (n+m)) ℂ) :
    twirl (biSpin m n) X = (((cup m n)ᴴ * X).trace / ((n+m:ℕ) + 1)) • cup m n := by
  rw [intertwiner_tensor_top (twirl_intertwines (continuous_biSpin m n) (biSpin_mul m n) X),
    twirl_trace (continuous_biSpin m n) X _ (cupH_biSpin m n)]

theorem triple (m n : ℕ) (i j : Ix (n+m)) (a b : Ix m) (c d : Ix n) :
    ∫ q, conj (spin (n+m) q i j) * (spin m q a b * spin n q c d) ∂prob3 =
      cup m n (a,c) i * conj (cup m n (b,d) j) / ((n+m:ℕ) + 1) := by
  change (∫ q, _ * biSpin m n q (a,c) (b,d) ∂prob3) = _
  rw [← twirl_single (continuous_biSpin m n), twirl_biSpin, trace_mul_single]
  simp only [MulOpposite.op_one, one_smul, conjTranspose_apply]
  exact (div_mul_eq_mul_div ..).trans (by rw [mul_comm]; rfl)

/-! ## Approximation and completeness -/

private theorem peak_cont : Continuous (fun q => 1 + z q) :=
  continuous_const.add (cm_z (k := 0)).continuous

private theorem peak_pos (q : S3) : 0 ≤ 1 + z q := by linarith [(z_mem q).1]

private theorem peak_max (q : S3) (hne : q ≠ 1) : 1 + z q < 1 + z 1 := by
  rw [z_one, add_lt_add_iff_left]
  refine lt_of_le_of_ne (z_mem q).2 fun h => hne (ext_xyz_z ?_ h)
  have := sq_xyz_add_sq_z q
  rw [h, one_pow, add_eq_right, sq_eq_zero_iff, rad_eq_zero] at this
  rw [this, xyz_one]

private theorem peak_mean_pos (n : ℕ) : 0 < ∫ q, (1 + z q)^n ∂prob3 := by
  refine integral_pos_of_integrable_nonneg_nonzero (peak_cont.pow n) (ci (peak_cont.pow n))
    (fun q => pow_nonneg (peak_pos q) n) (x := 1) ?_
  rw [z_one]; positivity

theorem approx_pos (n : ℕ) (q : S3) : 0 ≤ approx n q :=
  div_nonneg (pow_nonneg (peak_pos q) n) (peak_mean_pos n).le

theorem continuous_approx (n : ℕ) : Continuous (approx n) :=
  (peak_cont.pow n).div_const _

theorem integral_approx (n : ℕ) : ∫ q, approx n q ∂prob3 = 1 := by
  unfold approx
  rw [integral_div, div_self (peak_mean_pos n).ne']

theorem approx_tendsto [CompleteSpace E] (hf : Continuous f) :
    Tendsto (fun n => ∫ q, approx n q • f q ∂prob3) atTop (𝓝 (f 1)) := by
  simpa only [approx, div_eq_inv_mul, mul_smul, integral_smul, setIntegral_univ] using
    tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
      (μ := prob3) isCompact_univ peak_cont.continuousOn (fun q _ => peak_max q)
      (fun q _ => peak_pos q) (by rw [z_one]; norm_num) (by simp) hf.continuousOn

theorem cont_bound {X G : Type*} [TopologicalSpace X] [CompactSpace X] [SeminormedAddGroup G]
    {g : X → G} (hg : Continuous g) : ∃ C, ∀ x, ‖g x‖ ≤ C :=
  (isCompact_univ.exists_bound_of_continuousOn hg.continuousOn).imp
    fun _ h x => h x (mem_univ _)

theorem ci_smul {X R G : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [CompactSpace X] [NormedRing R] [NormedAddCommGroup G] [Module R G] [IsBoundedSMul R G]
    {μ : Measure X} {a : X → R} {f : X → G} (ha : Continuous a) (hf : Integrable f μ) :
    Integrable (fun x => a x • f x) μ :=
  let ⟨_,h⟩ := cont_bound ha
  hf.bdd_smul _ ha.aestronglyMeasurable (.of_forall h)

theorem approx_induction (P : (S3 → ℝ) → Prop) (n : ℕ)
    (ha : ∀ {f g}, P f → P g → P (f + g)) (hs : ∀ (c : ℝ) {f}, P f → P (c • f))
    (hc : ∀ k ≤ n, P (character k)) : P (approx n) := by
  let F m k q := (1 + z q)^m * character k q
  have h (m k : ℕ) (hm : m + k ≤ n) : P (F m k) := by
    induction m generalizing k with
    | zero =>
      simpa only [F, pow_zero, one_mul] using hc k (by omega)
    | succ m ih =>
      cases k with
      | zero =>
        have e : F (m+1) 0 = F m 0 + (2:ℝ)⁻¹ • F m 1 := by
          ext q
          simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, character_one_degree,
            character_zero_degree, pow_succ]
          ring
        exact e.symm ▸ ha (ih 0 (by omega)) (hs _ (ih 1 (by omega)))
      | succ k =>
        have e : F (m+1) (k+1) = F m (k+1) + (2:ℝ)⁻¹ • (F m (k+2) + F m k) := by
          ext q
          simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
          rw [← mul_add, ← character_rec]
          ring
        rw [e]
        exact ha (ih _ (by omega)) (hs _ (ha (ih _ (by omega)) (ih _ (by omega))))
  unfold approx
  simpa only [F, character_zero_degree, mul_one, div_eq_inv_mul, Pi.smul_def,
    smul_eq_mul] using hs (∫ q, (1 + z q)^n ∂prob3)⁻¹ (h n 0 le_rfl)

/-- Averaging with `approx n` is a linear combination of the projectors
of degrees at most n. -/
theorem smooth_approx_induction (hf : Integrable f prob3)
    (P : (S3 → E) → Prop) (n : ℕ)
    (ha : ∀ {u v}, P u → P v → P (u + v)) (hs : ∀ (c : ℝ) {u}, P u → P (c • u))
    (hc : ∀ k ≤ n, P (project k f)) :
    P (fun p => ∫ q, approx n (q⁻¹*p) • f q ∂prob3) := by
  let g (a : S3 → ℝ) p := ∫ q, a (q⁻¹*p) • f q ∂prob3
  refine (approx_induction (fun a => Continuous a ∧ P (g a)) n ?_ ?_ ?_).2
  · rintro a b ⟨ac,pa⟩ ⟨bc,pb⟩
    have e : g (a+b) = g a + g b := by
      ext p
      have h : Continuous (fun q => q⁻¹*p) := continuous_inv.mul continuous_const
      simp only [g, Pi.add_apply, add_smul]
      exact integral_add (ci_smul (ac.comp h) hf) (ci_smul (bc.comp h) hf)
    exact ⟨ac.add bc, e.symm ▸ ha pa pb⟩
  · rintro r a ⟨ac,pa⟩
    have e : g (r • a) = r • g a := by
      ext p; simp only [g, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]
    exact ⟨continuous_const.smul ac, e.symm ▸ hs r pa⟩
  · intro k hk
    have e : g (character k) = (k+1:ℝ)⁻¹ • project k f := by
      ext p
      simp only [g, Pi.smul_apply, project, kernel, mul_smul, integral_smul]
      rw [inv_smul_smul₀ (by positivity : (k+1:ℝ) ≠ 0)]
    exact ⟨continuous_character k, e.symm ▸ hs _ (hc k hk)⟩

section
variable [CompleteSpace E]

private theorem tests_zero (hf : Integrable f prob3) (hp : ∀ n, project n f = 0)
    {a : S3 → ℝ} (ha : Continuous a) :
    ∫ q, a q • f q ∂prob3 = 0 := by
  let g (n : ℕ) q p := a p • (approx n (q⁻¹*p) • f q)
  have gi (n) : Integrable (Function.uncurry (g n)) (prob3.prod prob3) :=
    ci_smul (ha.comp continuous_snd) <| ci_smul
      ((continuous_approx n).comp (continuous_fst.inv.mul continuous_snd)) (hf.comp_fst _)
  have gz (n) : ∫ q, ∫ p, g n q p ∂prob3 ∂prob3 = 0 := by
    have h := smooth_approx_induction hf (· = 0) n
      (by rintro _ _ rfl rfl; exact add_zero _) (by rintro r _ rfl; exact smul_zero _) (fun k _ => hp k)
    rw [integral_integral_swap (gi n), ← integral_zero (G := E) (μ := prob3)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only [g]
    rw [integral_smul, congrFun h p, Pi.zero_apply, smul_zero]
  obtain ⟨C,hC⟩ := cont_bound ha
  have gt : Tendsto (fun n => ∫ q, ∫ p, g n q p ∂prob3 ∂prob3)
      atTop (𝓝 (∫ q, a q • f q ∂prob3)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => C * ‖f q‖)
      (fun n => (gi n).integral_prod_left.aestronglyMeasurable)
      (hf.norm.const_mul C) (fun n => .of_forall fun q => ?_) (.of_forall fun q => ?_)
    · have ha' : Continuous (fun p => approx n (q⁻¹*p)) :=
        (continuous_approx n).comp (continuous_const.mul continuous_id')
      calc
        _ ≤ ∫ p, C * approx n (q⁻¹*p) * ‖f q‖ ∂prob3 := by
          refine norm_integral_le_of_norm_le
            (ci ((continuous_const.mul ha').mul continuous_const)) (.of_forall fun p => ?_)
          dsimp only [g]
          rw [smul_smul, norm_smul, norm_mul, Real.norm_of_nonneg (approx_pos ..)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC p) (approx_pos ..))
            (norm_nonneg _)
        _ = _ := by rw [integral_mul_const, integral_const_mul, int_left, integral_approx, mul_one]
    · have ha' : Continuous (fun p => a (q*p) • f q) :=
        (ha.comp (continuous_const.mul continuous_id')).smul continuous_const
      have h := approx_tendsto ha'
      rw [mul_one] at h
      refine h.congr' (.of_forall fun n => ?_)
      dsimp only
      rw [← int_left q (g n q)]
      simp only [g, inv_mul_cancel_left]
      exact integral_congr_ae (.of_forall fun p => smul_comm _ _ _)
  exact tendsto_nhds_unique gt (by simp only [gz]; exact tendsto_const_nhds)

theorem complete_ae (hf : Integrable f prob3) (hp : ∀ n, project n f = 0) : f =ᵐ[prob3] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun s hs => ?_
  have ht (n : ℕ) : 0 < 1 / (n+1:ℝ) := by positivity
  let w (n : ℕ) (q : S3) := (thickenedIndicator (ht n) s q : ℝ)
  have cw n : Continuous (w n) := NNReal.continuous_coe.comp (thickenedIndicator (ht n) s).continuous
  have h : Tendsto (fun n => ∫ q, w n q • f q ∂prob3)
      atTop (𝓝 (∫ q, s.indicator f q ∂prob3)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (ci_smul (cw n) hf).1)
      hf.norm (fun n => .of_forall fun q => ?_) (.of_forall fun q => ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by exact NNReal.coe_nonneg _ : 0 ≤ w n q)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      unfold w
      exact_mod_cast thickenedIndicator_le_one (ht n) s q
    · have hw := thickenedIndicator_tendsto_indicator_closure ht
        tendsto_one_div_add_atTop_nhds_zero_nat s
      rw [hs.closure_eq] at hw
      have hq := (NNReal.continuous_coe.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp hw q)).smul_const (f q)
      by_cases hq' : q ∈ s <;> simpa [w, hq'] using hq
  simp only [fun n => tests_zero hf hp (cw n), integral_indicator hs.measurableSet] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem complete (hf : Continuous f) (hp : ∀ n, project n f = 0) : f = 0 :=
  (Continuous.ae_eq_iff_eq prob3 hf continuous_zero).mp (complete_ae (ci hf) hp)

end

/-! ## The projectors -/

theorem int_right (p : S3) (f : S3 → E) :
    ∫ q, f (q*p) ∂prob3 = ∫ q, f q ∂prob3 :=
  (prob_mp_mul_right p).integral_comp
    ((continuous_id'.mul continuous_const).measurableEmbedding (mul_left_injective p)) f

theorem int_inv (f : S3 → E) :
    ∫ q, f q⁻¹ ∂prob3 = ∫ q, f q ∂prob3 :=
  prob_mp_inv.integral_comp (continuous_inv.measurableEmbedding inv_injective) f

theorem kernel_symm (n : ℕ) (p q : S3) : kernel n p q = kernel n q p := by
  rw [kernel, kernel, ← character_inv, mul_inv_rev, inv_inv]

theorem kernel_left (n : ℕ) (r p q : S3) :
    kernel n (r*p) (r*q) = kernel n p q := by
  rw [kernel, kernel, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem kernel_right (n : ℕ) (r p q : S3) :
    kernel n (p*r) (q*r) = kernel n p q := by
  rw [kernel, kernel, mul_inv_rev, mul_assoc, character_comm, mul_assoc,
    mul_inv_cancel_right]

theorem kernel_inv (n : ℕ) (p q : S3) : kernel n p⁻¹ q⁻¹ = kernel n p q := by
  rw [kernel_symm, kernel, kernel, inv_inv, character_comm]

theorem kernel_bound (n : ℕ) (p q : S3) : |kernel n p q| ≤ (n+1:ℝ)^2 := by
  rw [kernel, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n+1:ℝ)), sq]
  exact mul_le_mul_of_nonneg_left (abs_character_le ..) (by positivity)

theorem kernel_cont (n : ℕ) : Continuous (Function.uncurry (kernel n)) :=
  continuous_const.mul ((continuous_character n).comp (continuous_snd.inv.mul continuous_fst))

theorem continuous_kernel (n : ℕ) (p : S3) : Continuous (kernel n p) :=
  continuous_const.mul ((continuous_character n).comp (continuous_inv.mul continuous_const))

theorem project_left (n : ℕ) (p : S3) (f : S3 → E) :
    project n (fun q => f (p*q)) = fun q => project n f (p*q) := by
  ext q; symm
  rw [project, project, ← int_left p]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [kernel_left]

theorem project_right (n : ℕ) (p : S3) (f : S3 → E) :
    project n (fun q => f (q*p)) = fun q => project n f (q*p) := by
  ext q; symm
  rw [project, project, ← int_right p]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [kernel_right]

theorem project_inv (n : ℕ) (f : S3 → E) :
    project n (fun q => f q⁻¹) = fun q => project n f q⁻¹ := by
  ext q; symm
  rw [project, project, ← int_inv]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [kernel_inv]

theorem mul_antipode (p q : S3) : p * -q = -(p*q) :=
  Subtype.ext (mulQ_neg p.1 q.1)

theorem antipode_mul (p q : S3) : -p * q = -(p*q) :=
  Subtype.ext (neg_mulQ p.1 q.1)

theorem project_antipode (n : ℕ) (p : S3) (f : S3 → E) :
    project n f (-p) = (-1:ℝ)^n • project n f p := by
  rw [project, project, ← integral_smul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [kernel, kernel, mul_antipode, character_neg, mul_left_comm, mul_smul]

variable {g : S3 → E}

theorem project_zero (n : ℕ) : project n (0 : S3 → E) = 0 := by
  ext; simp [project]

theorem project_add (hf : Integrable f prob3) (hg : Integrable g prob3) (n) :
    project n (f+g) = project n f + project n g := by
  ext q
  simp only [project, Pi.add_apply, smul_add]
  exact integral_add (ci_smul (continuous_kernel n q) hf) (ci_smul (continuous_kernel n q) hg)

theorem project_sub (hf : Integrable f prob3) (hg : Integrable g prob3) (n) :
    project n (f-g) = project n f - project n g := by
  ext q
  simp only [project, Pi.sub_apply, smul_sub]
  exact integral_sub (ci_smul (continuous_kernel n q) hf) (ci_smul (continuous_kernel n q) hg)

theorem project_smul (n : ℕ) (f : S3 → E) (c : ℝ) :
    project n (c • f) = c • project n f := by
  ext q
  rw [project, Pi.smul_apply, project, ← integral_smul]
  exact integral_congr_ae (.of_forall fun _ => smul_comm _ _ _)

theorem project_sum {ι : Type*} (s : Finset ι) {a : ι → S3 → E}
    (h : ∀ i ∈ s, Integrable (a i) prob3) (n) :
    project n (∑ i ∈ s, a i) = ∑ i ∈ s, project n (a i) := by
  ext p
  simp only [Finset.sum_apply, project, Finset.smul_sum]
  exact integral_finsetSum s (fun i hi => ci_smul (continuous_kernel n p) (h i hi))

/-- Every output of the degree n projector factors linearly through spin n/2. -/
theorem exists_clm_project (hf : Integrable f prob3) (n) :
    ∃ L : CM (n+1) →L[ℝ] E, project n f = fun q => L (spin n q) := by
  let w A q := (n+1:ℝ) * (spin n q⁻¹ * A).trace.re
  let T A := ∫ q, w A q • f q ∂prob3
  have hi A : Integrable (fun q => w A q • f q) prob3 :=
    ci_smul (continuous_const.mul (Complex.continuous_re.comp
      (((continuous_spin n).comp continuous_inv).matrix_mul continuous_const).matrix_trace)) hf
  have add A B : T (A+B) = T A + T B := by
    unfold T
    rw [← integral_add (hi A) (hi B)]
    simp only [w, trace_add, Complex.add_re, mul_add, add_smul]
  have sm (r : ℝ) A : T (r • A) = r • T A := by
    unfold T
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    dsimp only [w]
    rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, mul_left_comm,
      mul_smul]
  refine ⟨LinearMap.toContinuousLinearMap ⟨⟨T,add⟩,sm⟩, ?_⟩
  ext q
  change project n f q = T (spin n q)
  unfold project kernel character T w
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [spin_mul]

theorem cm_project {k} (hf : Integrable f prob3) (n) : Cm S3 k (project n f) := by
  obtain ⟨L,hL⟩ := exists_clm_project hf n
  rw [hL]
  exact (cm_const (y := L)).clm_apply (cm_spin n)

theorem continuous_project (hf : Integrable f prob3) (n) : Continuous (project n f) :=
  (cm_project (k := 0) hf n).continuous

theorem lap_project (hf : Integrable f prob3) (n) :
    lap (project n f) = (-(n:ℝ)*(n+2)) • project n f := by
  obtain ⟨L,hL⟩ := exists_clm_project hf n
  rw [hL, lap_clm (cm_spin n)]
  ext q
  rw [lap_spin, Pi.smul_apply, ← map_smul, ← Complex.coe_smul]
  simp

theorem project_clm [CompleteSpace E] [CompleteSpace F] (hf : Integrable f prob3)
    (L : E →L[ℝ] F) (n) :
    project n (fun q => L (f q)) = fun q => L (project n f q) := by
  ext p
  rw [project, project, ← L.integral_comp_comm (ci_smul (continuous_kernel n p) hf)]
  simp only [map_smul]

/-! ## Complex synthesis -/

theorem kernel_spin (n : ℕ) (p q : S3) :
    (kernel n p q : ℂ) =
      (n+1:ℂ) * ∑ i, ∑ j, conj (spin n q i j) * spin n p i j := by
  rw [kernel, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, ofReal_character, spin_mul, spin_inv, trace, Finset.sum_comm]
  rfl

theorem continuous_conj_spin (n : ℕ) (i j) :
    Continuous (fun q => conj (spin n q i j)) :=
  (continuous_spin_apply n i j).star

theorem project_eq_synth {f : S3 → ℂ} (hf : Integrable f prob3) (n) :
    project n f = synth n (hat n f) := by
  ext1 p
  let g i j q := conj (spin n q i j) * f q * spin n p i j
  have gi i j : Integrable (g i j) prob3 :=
    (ci_smul (continuous_conj_spin n i j) hf).mul_const _
  have h (q : S3) : kernel n p q • f q = (n+1:ℂ) * ∑ i, ∑ j, g i j q := by
    rw [Complex.real_smul, kernel_spin, mul_assoc]
    simp only [Finset.sum_mul, mul_right_comm _ _ (f q), g]
  rw [project, synth, integral_congr_ae (.of_forall h), integral_const_mul,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => gi i j))]
  simp only [integral_finsetSum _ (fun j _ => gi _ j), g, integral_mul_const, hat, of_apply]

theorem continuous_synth (n) (A : CM (n+1)) : Continuous (synth n A) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_spin_apply n i j))

theorem int_synth {f : S3 → ℂ} (hf : Integrable f prob3) (n) (A : CM (n+1)) :
    ∫ q, f q * synth n A q ∂prob3 =
      (n+1:ℂ) * ∑ i, ∑ j, A i j * ∫ q, f q * spin n q i j ∂prob3 := by
  let g i j q := A i j * (f q * spin n q i j)
  have gi i j : Integrable (g i j) prob3 := by
    have : Integrable (fun q => spin n q i j * f q) prob3 :=
      ci_smul (continuous_spin_apply n i j) hf
    simpa only [mul_comm _ (f _)] using this.const_mul (A i j)
  have h q : f q * synth n A q = (n+1:ℂ) * ∑ i, ∑ j, g i j q := by
    rw [synth, mul_left_comm]
    simp only [Finset.mul_sum, mul_left_comm (f q), g]
  rw [integral_congr_ae (.of_forall h), integral_const_mul,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => gi i j))]
  simp only [integral_finsetSum _ (fun j _ => gi _ j), g, integral_const_mul]

private theorem dpos (n : ℕ) : (n+1:ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero

theorem hat_synth (n) (A : CM (n+1)) : hat n (synth n A) = A := by
  ext1 i j
  rw [hat, of_apply, int_synth (ci (continuous_conj_spin n i j))]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [ortho, ite_eq_left ⟨rfl,rfl⟩, mul_left_comm, mul_inv_cancel₀ (dpos n), mul_one]
  · intro b _ hb; rw [ortho, ite_eq_right (fun e => hb e.2.symm), mul_zero]
  · intro a _ ha; refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [ortho, ite_eq_right (fun e => ha e.1.symm), mul_zero]

theorem synth_deg (n) (A : CM (n+1)) : HasDegree n (synth n A) :=
  ⟨continuous_synth n A, by rw [project_eq_synth (ci (continuous_synth ..)), hat_synth]⟩

theorem hat_project (n) {f : S3 → ℂ} (hf : Integrable f prob3) :
    hat n (project n f) = hat n f := by
  rw [project_eq_synth hf, hat_synth]

theorem synth_zero (n) : synth n 0 = 0 := by
  ext1; simp [synth]

theorem synth_single (n) (i j : Ix n) (z : ℂ) (q : S3) :
    synth n (single i j z) q = (n+1:ℂ) * (z * spin n q i j) := by
  simp [synth, single, ite_and, ite_mul, Finset.sum_ite_irrel]

theorem spin_deg (n) (i j) : HasDegree n (fun q => spin n q i j) := by
  have h : (fun q => spin n q i j) = synth n (single i j (n+1:ℂ)⁻¹) := by
    ext1; rw [synth_single, mul_inv_cancel_left₀ (dpos n)]
  exact h.symm ▸ synth_deg n _

/-- Projectors act entrywise. -/
theorem project_entry [CompleteSpace E] {I J : Type*} [Fintype I] [Fintype J]
    {f : S3 → Matrix I J E} (hf : Integrable f prob3) (n q i j) :
    project n f q i j = project n (fun p => f p i j) q := by
  let : CompleteSpace (Matrix I J E) := inferInstanceAs (CompleteSpace (I → J → E))
  let L : Matrix I J E →L[ℝ] E :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  exact (congrFun (project_clm hf L n) q).symm

theorem project_spin (m n : ℕ) :
    project m (spin n) = if m = n then spin n else 0 := by
  ext q i j : 2
  rw [project_entry (ci (continuous_spin n))]
  split
  · subst m
    exact congrFun (spin_deg n i j).2 q
  · rename_i hm
    have h : hat m (fun p => spin n p i j) = 0 := Matrix.ext fun a b => ortho_ne hm a b i j
    rw [project_eq_synth (ci (continuous_spin_apply n i j)), h, synth_zero]; rfl

theorem hasDegree_spin (n) : HasDegree n (spin n) :=
  ⟨continuous_spin n, (project_spin n n).trans (ite_eq_left rfl)⟩

/-! ## Pure degrees -/

namespace HasDegree

theorem cm (hf : HasDegree n f) {k} : Cm S3 k f :=
  hf.2 ▸ cm_project (ci hf.1) n

theorem lap (hf : HasDegree n f) : S3.lap f = (-(n:ℝ)*(n+2)) • f :=
  hf.2 ▸ lap_project (ci hf.1) n

theorem exists_clm (hf : HasDegree n f) :
    ∃ L : CM (n+1) →L[ℝ] E, f = fun q => L (spin n q) :=
  hf.2 ▸ exists_clm_project (ci hf.1) n

theorem eq_synth {f : S3 → ℂ} (hf : HasDegree n f) : f = synth n (hat n f) :=
  hf.2.symm.trans (project_eq_synth (ci hf.1) n)

theorem parity (hf : HasDegree n f) (q : S3) : f (-q) = (-1:ℝ)^n • f q :=
  hf.2 ▸ project_antipode n q f

theorem left (hf : HasDegree n f) (p : S3) : HasDegree n (fun q => f (p*q)) :=
  ⟨hf.1.comp (continuous_const.mul continuous_id'), by rw [project_left, hf.2]⟩

theorem right (hf : HasDegree n f) (p : S3) : HasDegree n (fun q => f (q*p)) :=
  ⟨hf.1.comp (continuous_id'.mul continuous_const), by rw [project_right, hf.2]⟩

theorem inv (hf : HasDegree n f) : HasDegree n (fun q => f q⁻¹) :=
  ⟨hf.1.comp continuous_inv, by rw [project_inv, hf.2]⟩

theorem zero (n) : HasDegree n (0 : S3 → E) := ⟨continuous_zero, project_zero n⟩

theorem add (hf : HasDegree n f) (hg : HasDegree n g) : HasDegree n (f + g) :=
  ⟨hf.1.add hg.1, by rw [project_add (ci hf.1) (ci hg.1), hf.2, hg.2]⟩

theorem sub (hf : HasDegree n f) (hg : HasDegree n g) : HasDegree n (f - g) :=
  ⟨hf.1.sub hg.1, by rw [project_sub (ci hf.1) (ci hg.1), hf.2, hg.2]⟩

theorem smul (hf : HasDegree n f) (c : ℝ) : HasDegree n (c • f) :=
  ⟨continuous_const.smul hf.1, by rw [project_smul, hf.2]⟩

theorem clm [CompleteSpace E] [CompleteSpace F] (hf : HasDegree n f) (L : E →L[ℝ] F) :
    HasDegree n (fun q => L (f q)) :=
  ⟨L.continuous.comp hf.1, by rw [project_clm (ci hf.1), hf.2]⟩

end HasDegree

theorem character_deg (n) : HasDegree n (character n) :=
  (hasDegree_spin n).clm (LinearMap.toContinuousLinearMap
    { toFun := fun A => A.trace.re
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp })

theorem kernel_deg (n) (p : S3) : HasDegree n (kernel n p) :=
  ((character_deg n).right p).inv.smul _

theorem z_deg : HasDegree 1 z := by
  have h : z = (2:ℝ)⁻¹ • character 1 := by
    ext; rw [Pi.smul_apply, character_one_degree, smul_eq_mul]; ring
  exact h.symm ▸ (character_deg 1).smul _

theorem project_zero_degree (f : S3 → E) (p) :
    project 0 f p = ∫ q, f q ∂prob3 := by
  simp [project, kernel, character_zero_degree]

variable [CompleteSpace E]

theorem hasDegree_const (v : E) : HasDegree 0 (fun _ => v) :=
  ⟨continuous_const, by ext; rw [project_zero_degree, integral_const, probReal_univ, one_smul]⟩

theorem HasDegree.project_of_deg (hf : HasDegree n f) (m) :
    project m f = if m = n then f else 0 := by
  obtain ⟨L,rfl⟩ := hf.exists_clm
  rw [project_clm (ci (continuous_spin n)), project_spin]
  split
  · rfl
  · exact funext fun _ => map_zero L

theorem project_deg (hf : Integrable f prob3) (n) : HasDegree n (project n f) := by
  obtain ⟨L,hL⟩ := exists_clm_project hf n
  exact hL.symm ▸ (hasDegree_spin n).clm L

theorem project_project (hf : Integrable f prob3) (m n) :
    project m (project n f) = if m = n then project n f else 0 :=
  (project_deg hf n).project_of_deg m

theorem project_ext (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n, project n f = project n g) : f = g :=
  sub_eq_zero.mp (complete (hf.sub hg)
    fun n => by rw [project_sub (ci hf) (ci hg), h, sub_self])

/-! ## Finite spectrum -/

private theorem project_partial (hf : Integrable f prob3) (n m : ℕ) :
    project m (∑ k ∈ Finset.range (n+1), project k f) =
      if m ≤ n then project m f else 0 := by
  rw [project_sum _ (fun k _ => ci (continuous_project hf k))]
  simp [project_project hf]

theorem through_iff :
    Through n f ↔ Continuous f ∧ ∀ m > n, project m f = 0 := by
  constructor
  · rintro ⟨hf,h⟩
    refine ⟨hf, fun m hm => ?_⟩
    rw [← h, project_partial (ci hf), ite_eq_right (not_le.mpr hm)]
  · rintro ⟨hf,h⟩
    refine ⟨hf, project_ext (Finset.sum_induction _ _ (fun _ _ => Continuous.add)
      continuous_zero (fun k _ => continuous_project (ci hf) k))
      hf fun m => ?_⟩
    rw [project_partial (ci hf)]
    split
    · rfl
    · exact (h m (by omega)).symm

theorem HasDegree.through (hf : HasDegree n f) : Through n f :=
  through_iff.mpr ⟨hf.1, fun m hm => by rw [hf.project_of_deg, ite_eq_right (by omega)]⟩

namespace Through

theorem high (hf : Through n f) : ∀ m > n, project m f = 0 :=
  (through_iff.mp hf).2

theorem mono (hf : Through n f) (h : n ≤ k) : Through k f :=
  through_iff.mpr ⟨hf.1, fun m hm => hf.high m (by omega)⟩

theorem zero (n) : Through n (0 : S3 → E) := (HasDegree.zero n).through

theorem const (n) (v : E) : Through n (fun _ => v) :=
  (hasDegree_const v).through.mono (Nat.zero_le n)

theorem add (hf : Through n f) (hg : Through n g) : Through n (f + g) :=
  through_iff.mpr ⟨hf.1.add hg.1, fun m hm => by
    rw [project_add (ci hf.1) (ci hg.1), hf.high m hm, hg.high m hm, add_zero]⟩

theorem const_smul (hf : Through n f) (c : ℝ) : Through n (c • f) :=
  through_iff.mpr ⟨continuous_const.smul hf.1, fun m hm => by
    rw [project_smul, hf.high m hm, smul_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) {a : ι → S3 → E} (h : ∀ i ∈ s, Through n (a i)) :
    Through n (∑ i ∈ s, a i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero n) h

theorem clm [CompleteSpace F] (hf : Through n f) (L : E →L[ℝ] F) :
    Through n (fun q => L (f q)) :=
  through_iff.mpr ⟨L.continuous.comp hf.1, fun m hm => by
    rw [project_clm (ci hf.1), hf.high m hm]
    exact funext fun _ => map_zero L⟩

theorem smul_const {f : S3 → ℝ} (hf : Through n f) (a : E) :
    Through n (fun q => f q • a) :=
  hf.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight a)

theorem induction (hf : Through n f) (P : (S3 → E) → Prop)
    (deg : ∀ k ≤ n, ∀ g, HasDegree k g → P g)
    (add : ∀ f g, P f → P g → P (f + g)) : P f :=
  hf.2 ▸ Finset.sum_induction _ P add (deg n le_rfl 0 (HasDegree.zero n))
    (fun k hk => deg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _ (project_deg (ci hf.1) k))

theorem cm {k} (hf : Through n f) : Cm S3 k f :=
  hf.induction _ (fun _ _ _ h => h.cm) (fun _ _ => Cm.add)

end Through

theorem approx_through (n) : Through n (approx n) :=
  approx_induction _ n Through.add (fun c _ h => h.const_smul c)
    (fun k hk => (character_deg k).through.mono hk)

theorem smooth_approx (hf : Integrable f prob3) (n) :
    Through n (fun p => ∫ q, approx n (q⁻¹*p) • f q ∂prob3) :=
  smooth_approx_induction hf _ n Through.add (fun c _ h => h.const_smul c)
    (fun k hk => (project_deg hf k).through.mono hk)

/-! ## Products -/

theorem HasDegree.mul {f g : S3 → ℂ} (hf : HasDegree m f) (hg : HasDegree n g) :
    Through (m+n) (f * g) := by
  refine through_iff.mpr ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  suffices h : hat k (f * g) = 0 by
    rw [project_eq_synth (ci (hf.1.mul hg.1)), h, synth_zero]
  ext1 i j
  let w q := conj (spin k q i j)
  have cw : Continuous w := continuous_conj_spin k i j
  have step (r) (a b : S3 → ℂ) (ha : Continuous a) (hb : HasDegree r b)
      (h : ∀ u v, ∫ q, w q * (spin r q u v * a q) ∂prob3 = 0) :
      ∫ q, w q * (a q * b q) ∂prob3 = 0 := by
    simp_rw [← mul_assoc]
    rw [hb.eq_synth, int_synth (f := fun q => w q * a q) (ci (cw.mul ha))]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
      mul_eq_zero_of_right _ ?_)
    exact (integral_congr_ae (.of_forall (fun q =>
      (mul_assoc ..).trans (congrArg (w q * ·) (mul_comm ..))))).trans (h u v)
  exact step n f g hf.1 hg (fun u v => step m _ f (continuous_spin_apply n u v) hf
    (fun a b => triple_high (by omega) i j a b u v))

theorem Through.mul {f g : S3 → ℂ} (hf : Through m f) (hg : Through n g) :
    Through (m+n) (f * g) := by
  refine hf.induction (fun a => Through (m+n) (a*g)) (fun k hk a ha =>
    hg.induction (fun b => Through (m+n) (a*b))
      (fun _ hj _ hb => (ha.mul hb).mono (Nat.add_le_add hk hj)) ?_) ?_
  · intro _ _ hx hy; rw [mul_add]; exact hx.add hy
  · intro _ _ hx hy; rw [add_mul]; exact hx.add hy

theorem through_of_dual (hf : Continuous f)
    (h : ∀ L : E →L[ℝ] ℂ, Through n (fun q => L (f q))) : Through n f := by
  refine through_iff.mpr ⟨hf, fun k hk => funext fun q =>
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => ?_⟩
  let L := Complex.ofRealCLM.comp l
  have hp := (h L).high k hk
  rw [project_clm (ci hf)] at hp
  exact Complex.ofReal_eq_zero.mp (congrFun hp q)

theorem Through.smul {f : S3 → ℝ} (hf : Through m f) (hg : Through n g) :
    Through (m+n) (fun q => f q • g q) := by
  refine through_of_dual (hf.1.smul hg.1) fun L => ?_
  simp_rw [map_smul]
  exact (hf.clm Complex.ofRealCLM).mul (hg.clm L)

theorem rot3_deg : HasDegree 2 rot3 := by
  rw [funext rot3_eq]
  exact (hasDegree_spin 2).clm (LinearMap.toContinuousLinearMap
    { toFun := fun A => dipole * A * dipoleᴴ
      map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; rw [Matrix.mul_smul, smul_mul]; rfl })

theorem rotate_deg (x : S2) (i) : HasDegree 2 (fun q => (S2.rotate q x).1 i) := by
  let v : CV 3 := fun j => x.1 j
  have h : (fun q => (S2.rotate q x).1 i) = fun q => ((rot3 q *ᵥ v) i).re := by
    unfold v; ext; rw [rot3_mulVec_cast]; rfl
  rw [h]
  exact rot3_deg.clm (LinearMap.toContinuousLinearMap
    { toFun := fun A => ((A *ᵥ v) i).re
      map_add' := by intros; rw [add_mulVec]; rfl
      map_smul' := by intros; rw [smul_mulVec]; simp })

/-! ## Finite interpolation -/

/-- Sample a finite-dimensional feature map on a basis of its span. -/
theorem interpolate_map {X G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (f : X → G) :
    ∃ (k : ℕ) (p : Fin k → X) (L : Fin k → G →ₗ[ℝ] ℝ),
      ∀ x, f x = ∑ i, L i (f x) • f (p i) := by
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent ℝ (range f)
  have := hi.finite
  let := Fintype.ofFinite s
  let V := Submodule.span ℝ (range (Subtype.val : s → G))
  let B : Module.Basis s ℝ V := Module.Basis.span hi
  choose p hp using (fun i : s => hs i.2)
  choose L hL using (fun i : s => (B.coord i).exists_extend)
  let e := (Fintype.equivFin s).symm
  refine ⟨_, p ∘ e, L ∘ e, fun x => ?_⟩
  dsimp only [Function.comp_apply]
  rw [e.sum_comp (fun i => L i (f x) • f (p i))]
  let y : V := ⟨f x, by
    unfold V
    rw [Subtype.range_val, he]
    exact Submodule.subset_span (mem_range_self x)⟩
  have h := congrArg V.subtype (B.sum_repr y).symm
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, hp]
  have : L i (f x) = (B.repr y) i := DFunLike.congr_fun (hL i) y
  rw [this]
  exact congrArg (_ • ·) (Module.Basis.coe_span_apply hi i)

theorem through_pi {I : Type*} [Fintype I] {G : I → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] {f : S3 → (i : I) → G i}
    (hf : ∀ i, Through n (fun q => f q i)) : Through n f := by
  have hc : Continuous f := continuous_pi fun i => (hf i).1
  refine through_iff.mpr ⟨hc, fun k hk => funext fun q => funext fun i => ?_⟩
  exact congrFun ((project_clm (ci hc) (ContinuousLinearMap.proj i) k).symm.trans
    ((hf i).high k hk)) q

theorem interpolate (n) :
    ∃ (l : ℕ) (p : Fin l → S3) (w : Fin l → S3 → ℝ), (∀ i, Through n (w i)) ∧
    ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {f : S3 → G},
      Through n f → ∀ q, f q = ∑ i, w i q • f (p i) := by
  let D (q : S3) (k : Fin (n+1)) := spin k q
  have hd : Through n D :=
    through_pi fun k => (hasDegree_spin k).through.mono (by omega)
  obtain ⟨l,p,L,h⟩ := interpolate_map D
  refine ⟨l, p, fun i q => L i (D q), fun i => hd.clm (L i).toContinuousLinearMap, ?_⟩
  intro G _ _ _ f hf q
  refine hf.induction (fun f => f q = ∑ i, L i (D q) • f (p i)) ?_ ?_
  · intro k hk g hg
    obtain ⟨A,rfl⟩ := hg.exists_clm
    have hx := congrArg A (congrFun (h q) ⟨k,by omega⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul] at hx
    exact hx
  · intro g g' hg hg'
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    exact congrArg₂ (·+·) hg hg'

/-! ## Spectral characterization -/

section
omit [CompleteSpace E]

theorem deriv_int {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {g g' : ℝ → X → E}
    (hg : ∀ t, Continuous (g t)) (h' : Continuous (Function.uncurry g'))
    (hd : ∀ t x, HasDerivAt (fun s => g s x) (g' t x) t) (t) :
    HasDerivAt (fun s => ∫ x, g s x ∂μ) (∫ x, g' t x ∂μ) t := by
  obtain ⟨s,hs,cs⟩ := exists_compact_mem_nhds t
  obtain ⟨C,hC⟩ := (hs.prod (isCompact_univ (X := X))).exists_bound_of_continuousOn h'.continuousOn
  have hc : Continuous (g' t) := h'.comp (continuous_const.prodMk continuous_id')
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := g') cs
    (.of_forall fun u => (ci (hg u)).1) (ci (hg t)) (ci hc).1
    (.of_forall fun x u hu => hC (u,x) ⟨hu,mem_univ _⟩) (integrable_const C)
    (.of_forall fun x u _ => hd u x)).2

theorem deriv_project {f f' : ℝ → S3 → E} (hf : ∀ t, Continuous (f t))
    (h' : Continuous (Function.uncurry f'))
    (hd : ∀ t q, HasDerivAt (fun s => f s q) (f' t q) t) (n p t) :
    HasDerivAt (fun s => project n (f s) p) (project n (f' t) p) t :=
  deriv_int (g' := fun t q => kernel n p q • f' t q)
    (fun s => (continuous_kernel n p).smul (hf s))
    (((continuous_kernel n p).comp continuous_snd).smul h')
    (fun s q => (hd s q).const_smul _) t

theorem continuous_Qderiv (hf : Cm S3 1 f) (i) : Continuous (Qderiv i f) :=
  (hf.frD (r := 0) isDFrame i (by simp)).continuous

theorem Qderiv_project (hf : Cm S3 1 f) (i n) :
    Qderiv i (project n f) = project n (Qderiv i f) := by
  let a (t : ℝ) := exp (t • Pi.single i 1)
  have ca : Continuous a :=
    (cd_exp (k := 0)).continuous.comp (continuous_id'.smul continuous_const)
  ext p
  have h := deriv_project (f := fun t q => f (a t*q)) (f' := fun t q => Qderiv i f (a t*q))
    (fun _ => hf.continuous.comp (continuous_const.mul continuous_id'))
    ((continuous_Qderiv hf i).comp ((ca.comp continuous_fst).mul continuous_snd))
    (fun _ _ => hasDerivAt_Qflow (hf _)) n p 0
  simp only [project_left, a, zero_smul, exp_zero, one_mul] at h
  exact (hasDerivAt_Qflow_zero (cm_project (ci hf.continuous) n p) i).unique h

theorem Qderivs_project (hf : Cm S3 ∞ f) (w n) :
    Qderivs w (project n f) = project n (Qderivs w f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Qderivs_cons, Qderivs_cons, ih, Qderiv_project ((hf.Qderivs w).of_le (by simp))]

theorem HasDegree.Qderiv (hf : HasDegree n f) (i) : HasDegree n (Qderiv i f) :=
  ⟨continuous_Qderiv hf.cm i, by rw [← Qderiv_project hf.cm, hf.2]⟩

theorem project_eigen (hf : Cm S3 2 f) (n) :
    project n (lap f) = (-(n:ℝ)*(n+2)) • project n f := by
  have h (i) : Cm S3 1 (Qderiv i f) := hf.frD isDFrame i le_rfl
  rw [← lap_project (ci hf.continuous), lap, lap,
    project_sum _ (fun i _ => ci (continuous_Qderiv (h i) i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Qderiv_project (hf.of_le (by decide)), Qderiv_project (h i)]

theorem project_zero_of_eigen (hf : Cm S3 2 f) {c : ℝ} (he : lap f = c • f)
    (hne : -(n:ℝ)*(n+2) ≠ c) : project n f = 0 := by
  have h := project_eigen hf n
  rw [he, project_smul] at h
  exact (smul_eq_zero.mp (show (-(n:ℝ)*(n+2)-c) • project n f = 0 from
    (sub_smul ..).trans (sub_eq_zero.mpr h.symm))).resolve_left (sub_ne_zero.mpr hne)

end

theorem deg_iff : HasDegree n f ↔ Cm S3 2 f ∧ lap f = (-(n:ℝ)*(n+2)) • f := by
  refine ⟨fun h => ⟨h.cm,h.lap⟩, ?_⟩
  rintro ⟨hf,he⟩
  have hi := ci (μ := prob3) hf.continuous
  refine ⟨hf.continuous, project_ext (continuous_project hi n) hf.continuous fun m => ?_⟩
  rw [project_project hi]
  split
  · subst m; rfl
  · rename_i h
    refine (project_zero_of_eigen hf he ?_).symm
    intro e
    have hz : ((m:ℝ) - n)*(m+n+2) = 0 := by linarith only [e]
    exact h (by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity)))

/-! ## Smooth convergence -/

section
omit [CompleteSpace E]

theorem project_bound (f : S3 → E) {B : ℝ} (hb : ∀ q, ‖f q‖ ≤ B) (n p) :
    ‖project n f p‖ ≤ (n+1:ℝ)^2 * B := by
  rw [project]
  convert norm_integral_le_of_norm_le (integrable_const (μ := prob3) ((n+1:ℝ)^2 * B))
    (.of_forall fun q => ?_) using 1
  · rw [integral_const, probReal_univ, one_smul]
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (kernel_bound ..) (hb q) (norm_nonneg _) (sq_nonneg _)

private theorem rapid_aux (hf : Cm S3 ∞ f) (n : ℕ) (q : S3) (k : ℕ)
    (w : List (Fin 3)) {B : ℝ}
    (hb : ∀ l : List (Fin 3), l.length ≤ w.length + 2*k → ∀ p, ‖Qderivs l f p‖ ≤ B) :
    (n+1:ℝ)^(2*k) * ‖Qderivs w (project n f) q‖ ≤ 4^k * ((n+1:ℝ)^2 * B) := by
  let g (l : List (Fin 3)) := Qderivs l (project n f) q
  change _ * ‖g w‖ ≤ _
  induction k generalizing w with
  | zero =>
    unfold g
    rw [Nat.mul_zero, pow_zero, pow_zero, one_mul, one_mul, Qderivs_project hf]
    exact project_bound _ (hb w (by omega)) n q
  | succ k ih =>
    have e : (∑ i, g (i::i::w)) = (-(n:ℝ)*(n+2)) • g w := by
      unfold g
      change ∑ i, Qderiv i (Qderiv i (Qderivs w (project n f))) q = _
      rw [← Finset.sum_apply, ← lap, Qderivs_project hf,
        lap_project (ci (hf.Qderivs w).continuous)]
      rfl
    let C := 4^k * ((n+1:ℝ)^2 * B)
    let z := (n+1:ℝ)^(2*k)
    have hsum : z * ‖∑ i : Fin 3, g (i::i::w)‖ ≤ 3*C := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold z; positivity)).trans ?_
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _i : Fin 3, C := Finset.sum_le_sum fun i _ => ih (i::i::w)
          (fun l hl => hb l (by simp only [List.length_cons] at hl; omega))
        _ = _ := by simp
    rw [e, neg_mul, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hsum
    have hw : z * ‖g w‖ ≤ C := ih w (fun l hl => hb l (by omega))
    rw [Nat.mul_add, Nat.mul_one, pow_add, pow_succ 4, mul_comm _ (4:ℝ), mul_assoc (4:ℝ)]
    change z * _ * _ ≤ 4*C
    linarith only [hw, hsum]

theorem rapid_bound (hf : Cm S3 ∞ f) (k : ℕ) (w : List (Fin 3)) {B : ℝ}
    (hb : ∀ l : List (Fin 3), l.length ≤ w.length + 2*k+2 → ∀ q, ‖Qderivs l f q‖ ≤ B)
    (n : ℕ) (q : S3) :
    (n+1:ℝ)^(2*k) * ‖Qderivs w (project n f) q‖ ≤ 4^(k+1) * B := by
  have h := rapid_aux hf n q (k+1) w (fun l hl => hb l (by omega))
  rw [Nat.mul_add, Nat.mul_one, add_comm (2*k), pow_add, mul_assoc,
    mul_left_comm (4^(k+1))] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem bound_Qderivs (hf : Cm S3 ∞ f) (k : ℕ) :
    ∃ C, ∀ l : List (Fin 3), l.length ≤ k → ∀ q, ‖Qderivs l f q‖ ≤ C := by
  choose c hc using fun l => cont_bound (hf.Qderivs l).continuous
  obtain ⟨C,hC⟩ := ((List.finite_length_le _ k).image c).bddAbove
  exact ⟨C, fun l hl q => (hc l q).trans (hC (mem_image_of_mem c hl))⟩

theorem rapid (hf : Cm S3 ∞ f) (k : ℕ) (w : List (Fin 3)) :
    ∃ C, ∀ (n : ℕ) q, (n+1:ℝ)^k * ‖Qderivs w (project n f) q‖ ≤ C := by
  obtain ⟨B,hb⟩ := bound_Qderivs hf (w.length + 2*k+2)
  refine ⟨_, fun n q => le_trans ?_ (rapid_bound hf k w hb n q)⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (by omega)) (norm_nonneg _)

theorem summable_bound (hf : Cm S3 ∞ f) (w : List (Fin 3)) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n q, ‖Qderivs w (project n f) q‖ ≤ u n := by
  obtain ⟨C,hC⟩ := rapid hf 2 w
  refine ⟨fun n => C/(n+1)^2, ?_, fun n q => (le_div_iff₀' (by positivity)).mpr (hC n q)⟩
  simpa only [← mul_div_assoc, mul_one, Nat.cast_add, Nat.cast_one] using
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2))).mul_left C

end

omit [CompleteSpace E] in
theorem hasSum_project {ι : Type*} [Countable ι] {a : ι → S3 → E} {u : ι → ℝ}
    (h : ∀ i, Integrable (a i) prob3) (hu : Summable u) (hb : ∀ i q, ‖a i q‖ ≤ u i)
    (hs : ∀ q, HasSum (fun i => a i q) (f q)) (n p) :
    HasSum (fun i => project n (a i) p) (project n f p) := by
  refine hasSum_integral_of_dominated_convergence (fun i _ => (n+1:ℝ)^2 * u i)
    (fun i => (ci_smul (continuous_kernel n p) (h i)).1)
    (fun i => .of_forall fun q => ?_) (.of_forall fun _ => hu.mul_left _) (integrable_const _)
    (.of_forall fun q => (hs q).const_smul (kernel n p q))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (kernel_bound ..) (hb i q) (norm_nonneg _) (sq_nonneg _)

theorem hasSum_of_bound (hf : Continuous f) {u : ℕ → ℝ}
    (hu : Summable u) (hb : ∀ n q, ‖project n f q‖ ≤ u n) (q) :
    HasSum (fun n => project n f q) (f q) := by
  let g q := ∑' n, project n f q
  have hc := continuous_project (ci hf)
  have hs q : HasSum (fun n => project n f q) (g q) :=
    (hu.of_norm_bounded (fun n => hb n q)).hasSum
  suffices g = f from this ▸ hs q
  refine project_ext (continuous_tsum hc hu hb) hf fun n => funext fun p => ?_
  rw [← (hasSum_project (fun i => ci (hc i)) hu hb hs n p).tsum_eq, tsum_eq_single n]
  · rw [project_project (ci hf), ite_eq_left rfl]
  · intro m hm
    rw [project_project (ci hf), ite_eq_right (Ne.symm hm)]; rfl

theorem hasSum (hf : Cm S3 ∞ f) : ∀ q, HasSum (fun n => project n f q) (f q) := by
  obtain ⟨_,hu,hb⟩ := summable_bound hf []
  exact hasSum_of_bound hf.continuous hu hb

/-! ## Orthogonality and bounds -/

variable [CompleteSpace F]

theorem int_project {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g : S3 → F} (hf : Continuous f) (hg : Continuous g) (B : E →L[ℝ] F →L[ℝ] G) (n) :
    ∫ q, B (f q) (project n g q) ∂prob3 =
      ∫ q, B (project n f q) (g q) ∂prob3 := by
  let t q p := B (f q) (kernel n q p • g p)
  have ct : Continuous (Function.uncurry t) :=
    (B.continuous.comp (hf.comp continuous_fst)).clm_apply
      ((kernel_cont n).smul (hg.comp continuous_snd))
  refine Eq.trans ?_ ((integral_integral_swap (f := t) (ci ct) (μ := prob3) (ν := prob3)).trans ?_)
  · exact integral_congr_ae (.of_forall fun q =>
      ((B (f q)).integral_comp_comm (ci_smul (continuous_kernel n q) (ci hg))).symm)
  · refine integral_congr_ae (.of_forall fun p => Eq.trans ?_
      ((B.flip (g p)).integral_comp_comm (ci_smul (continuous_kernel n p) (ci hf))))
    refine integral_congr_ae (.of_forall fun q => ?_)
    dsimp only [t]
    rw [map_smul, map_smul, kernel_symm]
    rfl

theorem HasDegree.orthogonal {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g : S3 → F} (hf : HasDegree m f) (hg : Continuous g) (hp : project m g = 0)
    (B : E →L[ℝ] F →L[ℝ] G) :
    ∫ q, B (f q) (g q) ∂prob3 = 0 := by
  rw [← hf.2, ← int_project hf.1 hg, hp]
  simp

theorem HasDegree.conj {f : S3 → ℂ} (hf : HasDegree m f) :
    HasDegree m (fun q => conj (f q)) :=
  hf.clm Complex.conjCLE.toContinuousLinearMap

theorem HasDegree.orthogonal_mul {f g : S3 → ℂ}
    (hf : HasDegree m f) (hg : Continuous g) (hp : project m g = 0) :
    ∫ q, f q * g q ∂prob3 = 0 :=
  hf.orthogonal hg hp (ContinuousLinearMap.mul ℝ ℂ)

theorem Qderivs_synth (n : ℕ) (A : CM (n+1)) (w) (q) :
    Qderivs w (synth n A) q =
      (n+1:ℂ) * ∑ i, ∑ j, A i j * Qderivs w (spin n) q i j := by
  let L : CM (n+1) →ₗ[ℂ] ℂ :=
    { toFun := fun X => (n+1:ℂ) * ∑ i, ∑ j, A i j * X i j
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c X; simp [Finset.mul_sum, mul_left_comm _ c] }
  exact congrFun (Qderivs_clm (cm_spin n) (L.restrictScalars ℝ).toContinuousLinearMap w) q

theorem hat_bound {f : S3 → ℂ} (hf : Integrable f prob3) (n i j) :
    ‖hat n f i j‖ ≤ ∫ q, ‖f q‖ ∂prob3 := by
  rw [hat, of_apply]
  refine norm_integral_le_of_norm_le hf.norm (.of_forall fun q => ?_)
  rw [norm_mul, Complex.norm_conj]
  apply mul_le_of_le_one_left (norm_nonneg _)
  simpa only [Qderivs_nil, List.length_nil, pow_zero] using norm_Qderivs_spin n [] q i j

theorem bound_Qderivs_project_complex {f : S3 → ℂ} (hf : Integrable f prob3) (n w q) :
    ‖Qderivs w (project n f) q‖ ≤ (n+1:ℝ)^(w.length+3) * ∫ p, ‖f p‖ ∂prob3 := by
  rw [project_eq_synth hf, Qderivs_synth, norm_mul]
  have h : ‖(n+1:ℂ)‖ = (n+1:ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h]
  let C := ∫ p, ‖f p‖ ∂prob3
  calc
    _ ≤ (n+1:ℝ) * ∑ _ : Ix n, ∑ _ : Ix n, C * (n+1:ℝ)^w.length := by
      refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ =>
        norm_sum_le_of_le _ fun j _ => ?_) (by positivity)
      rw [norm_mul]
      exact mul_le_mul (hat_bound hf n i j)
        ((norm_Qderivs_spin ..).trans (pow_le_pow_left₀ (by positivity) (by simp) _))
        (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    _ = _ := by simp [Ix, C]; ring

theorem bound_Qderivs_project (hf : Integrable f prob3) (n w q) :
    ‖Qderivs w (project n f) q‖ ≤ (n+1:ℝ)^(w.length+3) * ∫ p, ‖f p‖ ∂prob3 := by
  obtain ⟨l,hl,e⟩ := exists_dual_vector'' ℝ (Qderivs w (project n f) q)
  let L := Complex.ofRealCLM.comp l
  have hi : Integrable (fun p => L (f p)) prob3 := L.integrable_comp hf
  have h := bound_Qderivs_project_complex hi n w q
  rw [project_clm hf, Qderivs_clm (cm_project hf n)] at h
  have e' : ‖L (Qderivs w (project n f) q)‖ = ‖Qderivs w (project n f) q‖ := by
    change ‖(l _ : ℂ)‖ = _
    rw [Complex.norm_real, e]
    simp
  rw [← e']
  refine h.trans (mul_le_mul_of_nonneg_left (integral_mono hi.norm hf.norm fun p => ?_)
    (by positivity))
  change ‖(l _ : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact (l.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)

/-- Every Euclidean coordinate has degree one. -/
theorem coord_deg (i : Fin 4) : HasDegree 1 (fun q : S3 => q.1 i) := by
  let p : S3 := ⟨Pi.single i 1, by simp⟩
  have h (q : S3) : q.1 i = z (q * p⁻¹) :=
    ((re_mulQ_conj q.1 p.1).trans (dotProduct_single_one q.1 i)).symm
  rw [funext h]
  exact z_deg.right _

/-! ## Area normalization -/

open scoped Real

theorem area_eq_prob : area3 = ENNReal.ofReal (2 * π ^ 2) • prob3 := by
  unfold prob3 sph.prob
  rw [sph.area_three, smul_smul, ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top,
    one_smul]

omit [CompleteSpace E] in
theorem int_area (f : S3 → E) :
    ∫ q, f q ∂area3 = (2 * π ^ 2) • ∫ q, f q ∂prob3 := by
  rw [area_eq_prob, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3
