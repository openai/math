module
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Logic.Function.DependsOn

/-! Gaussian linear calculus for Restriction. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory ProbabilityTheory Filter Real Set
namespace BSD.H.Restrict.Prob

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  (μ : Measure E)

def avg : StrongDual ℝ E →ₗ[ℝ] ℝ where
  toFun X := X (∫ x, x ∂μ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [BorelSpace E]

/-- Covariance form. -/
abbrev cvs := covarianceBilinDual μ

def cg (X : StrongDual ℝ E) : ℝ :=
  avg μ X + cvs μ X X / 2

lemma cvs_comm (X Y : StrongDual ℝ E) : cvs μ X Y = cvs μ Y X :=
  covarianceBilinDual_comm ..

lemma cvs_nonneg (X : StrongDual ℝ E) : 0 ≤ cvs μ X X :=
  covarianceBilinDual_self_nonneg ..

lemma cg_add (X Y : StrongDual ℝ E) :
    cg μ (X+Y) = cg μ X + cg μ Y + cvs μ X Y := by
  simp only [cg, map_add, add_apply]
  rw [cvs_comm μ X Y]
  ring

variable [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ]

lemma memLp_id : MemLp id 2 μ :=
  IsGaussian.hasGaussianLaw_id.memLp_two

lemma avg_eq (X : StrongDual ℝ E) : avg μ X = ∫ x, X x ∂μ :=
  (X.integral_comp_comm IsGaussian.hasGaussianLaw_id.integrable).symm

lemma cvs_eq (X Y : StrongDual ℝ E) : cvs μ X Y = cov[X,Y; μ] :=
  covarianceBilinDual_eq_covariance (memLp_id μ) ..

lemma cvs_self (X : StrongDual ℝ E) : cvs μ X X = Var[X; μ] :=
  covarianceBilinDual_self_eq_variance (memLp_id μ) ..

lemma map_normal (X : StrongDual ℝ E) :
    μ.map X = gaussianReal (avg μ X) (cvs μ X X).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, avg_eq, cvs_self]

lemma exp_cg (X : StrongDual ℝ E) : ∫ x, exp (X x) ∂μ = exp (cg μ X) := by
  have h : HasLaw X (gaussianReal (avg μ X) (cvs μ X X).toNNReal) μ :=
    ⟨X.continuous.measurable.aemeasurable, map_normal μ X⟩
  simpa [mgf,cg,cvs_nonneg] using mgf_gaussianReal h 1

lemma integrable_exp (X : StrongDual ℝ E) : Integrable (fun x => exp (X x)) μ := by
  by_contra h
  simpa [exp_cg] using integral_undef h

/-- Exponential tilting. -/
def shift (μ : Measure E) (X : StrongDual ℝ E) := μ.tilted X

lemma map_shift (X Y : StrongDual ℝ E) :
    (shift μ X).map Y =
      gaussianReal (avg μ Y + cvs μ X Y) (cvs μ Y Y).toNNReal := by
  unfold shift
  let ν := gaussianReal (avg μ Y + cvs μ X Y) (cvs μ Y Y).toNNReal
  change _ = ν
  rw [← Measure.map_id (μ := ν)]
  symm
  refine Measure.ext_of_complexMGF_eq (by fun_prop) Y.continuous.measurable.aemeasurable ?_
  suffices hh : mgf id ν = mgf Y (μ.tilted X) from
    funext fun z => eqOn_complexMGF_of_mgf hh (x := z) (by simp [ν,integrableExpSet_id_gaussianReal])
  unfold ν
  rw [mgf_id_gaussianReal]
  funext t
  symm
  rw [mgf,integral_tilted,exp_cg]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← exp_add]
  rw [integral_div]
  change (∫ x, exp ((X+t • Y) x) ∂μ) / _ = _
  rw [exp_cg, ← exp_sub, cg_add]
  simp [cg]
  ring

instance (X : StrongDual ℝ E) : IsGaussian (shift μ X) :=
  isGaussian_of_map_eq_gaussianReal fun Y => ⟨_,_,map_shift μ X Y⟩

lemma avg_shift (X Y : StrongDual ℝ E) :
    avg (shift μ X) Y = avg μ Y + cvs μ X Y :=
  (gaussianReal_ext_iff.mp ((map_normal _ _).symm.trans (map_shift μ X Y))).1

lemma cvs_shift (X Y Z : StrongDual ℝ E) :
    cvs (shift μ X) Y Z = cvs μ Y Z := by
  have sq (Z) : cvs (shift μ X) Z Z = cvs μ Z Z := by
    have := (gaussianReal_ext_iff.mp ((map_normal _ _).symm.trans (map_shift μ X Z))).2
    simpa [cvs_nonneg] using congrArg (fun n : NNReal => (n : ℝ)) this
  have := sq (Y+Z)
  simp only [map_add, add_apply, sq] at this
  rw [cvs_comm _ Z Y, cvs_comm _ Z Y] at this
  linarith

lemma integral_shift (X : StrongDual ℝ E) (f : E → ℝ) :
    ∫ x, f x ∂(shift μ X) = ∫ x, exp (X x - cg μ X) * f x ∂μ := by
  rw [shift, integral_tilted, exp_cg]
  simp_rw [smul_eq_mul, ← exp_sub]

lemma real_shift (X : StrongDual ℝ E) {A : Set E} (ha : MeasurableSet A) :
    (shift μ X).real A = ∫ x in A, exp (X x - cg μ X) ∂μ := by
  have h (x : E) : exp (X x - cg μ X) * A.indicator (fun _ => 1) x =
      A.indicator (fun x => exp (X x - cg μ X)) x := by
    by_cases hx : x ∈ A <;> simp [hx]
  simpa [h, integral_indicator ha] using
    integral_shift μ X (A.indicator (fun _ => 1))

lemma integrable_density (X : StrongDual ℝ E) :
    Integrable (fun x => exp (X x - cg μ X)) μ := by
  simp_rw [exp_sub]
  exact (integrable_exp μ X).div_const _

lemma real_shift_le (X : StrongDual ℝ E) {A} (ha : MeasurableSet A) {a : ℝ}
    (h : ∀ x ∈ A, X x - cg μ X ≤ a) :
    (shift μ X).real A ≤ exp a * μ.real A := by
  rw [real_shift μ X ha, mul_comm]
  rw [← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrable_density μ X).integrableOn
    (integrable_const _).integrableOn ha (fun x hx => exp_le_exp.mpr (h x hx))

lemma real_le_shift (X : StrongDual ℝ E) {A} (ha : MeasurableSet A) {a : ℝ}
    (h : ∀ x ∈ A, a ≤ X x - cg μ X) :
    μ.real A ≤ exp (-a) * (shift μ X).real A := by
  rw [real_shift μ X ha, exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _),
    ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrable_const _).integrableOn
    (integrable_density μ X).integrableOn ha (fun x hx => exp_le_exp.mpr (h x hx))

lemma chernoff (X : StrongDual ℝ E) {A} (ha : MeasurableSet A) {a : ℝ}
    (h : ∀ x ∈ A, a ≤ X x - cg μ X) : μ.real A ≤ exp (-a) :=
  (real_le_shift μ X ha h).trans
    (mul_le_of_le_one_right (exp_pos _).le measureReal_le_one)

lemma ae_zero_of_sq (X : StrongDual ℝ E) (h : avg μ X = 0)
    (hs : cvs μ X X ≤ 0) : ∀ᵐ x ∂μ, X x = 0 := by
  have hm : μ.map X = Measure.dirac 0 := by
    simp [map_normal,h,toNNReal_of_nonpos hs]
  have he : ∀ᵐ x ∂(μ.map X), x = 0 := by simp [hm]
  exact ae_of_ae_map X.continuous.measurable.aemeasurable he

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]

lemma avg_map (L : E →L[ℝ] F) (X : StrongDual ℝ F) :
    avg (μ.map L) X = avg μ (X.comp L) := by
  rw [avg_eq, avg_eq, integral_map] <;> try fun_prop
  rfl

lemma cvs_map (L : E →L[ℝ] F) (X Y : StrongDual ℝ F) :
    cvs (μ.map L) X Y = cvs μ (X.comp L) (Y.comp L) := by
  rw [cvs_eq,cvs_eq,covariance_map] <;> try fun_prop
  rfl

variable {ι : Type*}

def coord (i : ι) : StrongDual ℝ (ι → ℝ) := ContinuousLinearMap.proj i

@[simp] lemma coord_apply (i : ι) (x : ι → ℝ) : coord i x = x i := rfl

abbrev listen (X : ι → StrongDual ℝ E) : E →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi X

variable [Fintype ι]

lemma avg_listen (X : ι → StrongDual ℝ E) (i) :
    avg (μ.map (listen X)) (coord i) = avg μ (X i) := avg_map ..

lemma cvs_listen (X : ι → StrongDual ℝ E) (i j) :
    cvs (μ.map (listen X)) (coord i) (coord j) = cvs μ (X i) (X j) := cvs_map ..

lemma linear_coord (X : StrongDual ℝ (ι → ℝ)) :
    ∃ a : ι → ℝ, X = ∑ i, a i • coord i := by
  classical
  refine ⟨fun i => X (Pi.single i 1), ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  have e : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    ext
    simp [Pi.single_apply]
  nth_rw 1 [e]
  simp [mul_comm]

lemma gaussian_ext_coord {P Q : Measure (ι → ℝ)} [IsGaussian P] [IsGaussian Q]
    (hm : ∀ i, avg P (coord i) = avg Q (coord i))
    (hc : ∀ i j, cvs P (coord i) (coord j) = cvs Q (coord i) (coord j)) : P = Q := by
  apply IsGaussian.ext_covarianceBilinDual
  · exact funext hm
  · change cvs P = cvs Q
    refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
    obtain ⟨a,rfl⟩ := linear_coord X
    obtain ⟨b,rfl⟩ := linear_coord Y
    simp [hc]

lemma map_listen_eq (ν : Measure F) [IsGaussian ν]
    {X : ι → StrongDual ℝ E} {Y : ι → StrongDual ℝ F}
    (hm : ∀ i, avg μ (X i) = avg ν (Y i))
    (hc : ∀ i j, cvs μ (X i) (X j) = cvs ν (Y i) (Y j)) :
    μ.map (listen X) = ν.map (listen Y) :=
  gaussian_ext_coord (by simpa only [avg_listen]) (by simpa only [cvs_listen])

/-- Marginal compatibility on a footprint. -/
structure Share (P Q : Measure (ι → ℝ)) (S : Set ι) : Prop where
  mean : ∀ i ∈ S, avg P (coord i) = avg Q (coord i)
  cov : ∀ i ∈ S, ∀ j ∈ S, cvs P (coord i) (coord j) = cvs Q (coord i) (coord j)

namespace Share

variable {P Q : Measure (ι → ℝ)} [IsGaussian P] [IsGaussian Q] {S : Set ι}

private def mask (S : Set ι) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  open scoped Classical in listen fun i => if i ∈ S then coord i else 0

private lemma mask_eq {i} (hi : i ∈ S) (x : ι → ℝ) : mask S x i = x i := by
  simp [mask,listen,hi]

private lemma agree (h : Share P Q S) : P.map (mask S) = Q.map (mask S) := by
  unfold mask
  apply map_listen_eq
  · intro i; split
    · exact h.mean _ (by assumption)
    · simp
  · intro i j
    split
    · split
      · exact h.cov _ (by assumption) _ (by assumption)
      · simp
    · simp

lemma measure_eq (h : Share P Q S) {A} (ha : MeasurableSet A)
    (dep : DependsOn (· ∈ A) S) : P A = Q A := by
  have eq : mask S ⁻¹' A = A :=
    Set.ext fun x => Iff.of_eq (dep (fun _ hi => mask_eq hi x))
  simpa [Measure.map_apply (mask S).continuous.measurable ha,eq]
    using congrArg (fun m : Measure _ => m A) h.agree

lemma cvs_eq (h : Share P Q S) {X Y : StrongDual ℝ (ι → ℝ)}
    (hx : DependsOn X S) (hy : DependsOn Y S) : cvs P X Y = cvs Q X Y := by
  have ex : X.comp (mask S) = X :=
    ContinuousLinearMap.ext fun x => hx fun _ hi => mask_eq hi x
  have ey : Y.comp (mask S) = Y :=
    ContinuousLinearMap.ext fun x => hy fun _ hi => mask_eq hi x
  simpa [cvs_map,ex,ey] using congrArg (fun m => cvs m X Y) h.agree

lemma tilted (h : Share P Q S) {X Y : StrongDual ℝ (ι → ℝ)}
    (ht : ∀ i ∈ S, cvs P X (coord i) = cvs Q Y (coord i)) :
    Share (shift P X) (shift Q Y) S where
  mean i hi := by rw [avg_shift, avg_shift, h.mean i hi, ht i hi]
  cov i hi j hj := by rw [cvs_shift, cvs_shift, h.cov i hi j hj]

end Share

omit [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ] in
lemma real_listen {A : Set (ι → ℝ)} (ha : MeasurableSet A)
    (X : ι → StrongDual ℝ E) :
    μ.real (listen X ⁻¹' A) = (μ.map (listen X)).real A := by
  rw [Measure.real,Measure.real,Measure.map_apply (by fun_prop) ha]

lemma real_listen_prod {κ : ι → Type*} [∀ i, Finite (κ i)]
    {X : ∀ i, κ i → StrongDual ℝ E}
    (h : ∀ i j, i ≠ j → ∀ a b, cvs μ (X i a) (X j b) = 0)
    {A : ∀ i, Set (κ i → ℝ)} (ha : ∀ i, MeasurableSet (A i)) :
    μ.real (⋂ i, listen (X i) ⁻¹' A i) =
    ∏ i, μ.real (listen (X i) ⁻¹' A i) := by
  have hind : iIndepFun (fun i => ⇑(listen (X i))) μ := by
    refine HasGaussianLaw.iIndepFun_of_covariance_eval
      (X := fun i a => X i a) ?_ ?_
    · change HasGaussianLaw (ContinuousLinearMap.pi (fun i => listen (X i))) μ
      exact IsGaussian.hasGaussianLaw_id.map_of_measurable
        (ContinuousLinearMap.pi (fun i => listen (X i))) (ContinuousLinearMap.continuous _).measurable
    · intro i j hij a b
      rw [← cvs_eq, h i j hij]
  have := congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul Finset.univ
    (fun i _ => ha i))
  simpa [Measure.real,ENNReal.toReal_prod] using this

/-- A distinguished packet plus one packet per i. -/
lemma real_listen_and_prod {κ : ι → Type} [∀ i, Finite (κ i)] {κ₀ : Type} [Finite κ₀]
    {X : ∀ i, κ i → StrongDual ℝ E} {Y : κ₀ → StrongDual ℝ E}
    (h : ∀ i j, i ≠ j → ∀ a b, cvs μ (X i a) (X j b) = 0)
    (h₀ : ∀ a i b, cvs μ (Y a) (X i b) = 0)
    {A : ∀ i, Set (κ i → ℝ)} {B} (ha : ∀ i, MeasurableSet (A i)) (hb : MeasurableSet B) :
    μ.real ((listen Y ⁻¹' B) ∩ ⋂ i, listen (X i) ⁻¹' A i) =
    μ.real (listen Y ⁻¹' B) * ∏ i, μ.real (listen (X i) ⁻¹' A i) := by
  let J : Option ι → Type := Option.rec (motive := fun _ => Type) κ₀ κ
  let fin : ∀ o, Finite (J o) := by intro o; cases o <;> simp [J] <;> infer_instance
  let z : ∀ o, J o → StrongDual ℝ E := Option.rec Y X
  let C : ∀ o, Set (J o → ℝ) := Option.rec B A
  have he : ∀ i j, i ≠ j → ∀ a b, cvs μ (z i a) (z j b) = 0 := by
    intro i j e a b
    cases i <;> cases j
    · contradiction
    · exact h₀ a _ b
    · rw [cvs_comm]
      exact h₀ b _ a
    · exact h _ _ (fun he => e (congrArg some he)) a b
  have hm (i : Option ι) : @MeasurableSet _ MeasurableSpace.pi (C i) := by
    cases i
    · exact hb
    · exact ha _
  have := @real_listen_prod _ _ _ _ μ _ _ _ _ _ _ J fin z he C hm
  rw [iInter_option, Fintype.prod_option] at this
  exact this

end BSD.H.Restrict.Prob

end OAI.NumberTheory.BirchSwinnertonDyer
