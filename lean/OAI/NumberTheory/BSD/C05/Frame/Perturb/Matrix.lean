module
public import OAI.NumberTheory.BSD.C05.Gauss.Moments
import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import OAI.NumberTheory.BSD.C05.Gauss.Cov
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Matrix estimates for perturbation

HS norm estimates, spherical averages, symmetric Gaussian noise,
spectral good event by fourth moments.
-/

noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory WithLp
namespace OAI.NumberTheory.BSD.GFrame.Perturb
set_option synthInstance.maxSize 512

section Probability

section Angular

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]
local notation "Op" => H →L[ℝ] H
local notation "G" => (unitary Op)

private local instance : ContinuousStar Op :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

private local instance : CompactSpace G := by
  refine isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : Op) 1).of_isClosed_subset isClosed_unitary ?_)
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hA, one_mul]

private def left : Measure G := Measure.haarMeasure ⊤

private local instance : IsProbabilityMeasure (left H) :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

private def rot : Measure G := (left H).inv

private local instance : IsProbabilityMeasure (rot H) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private local instance : (rot H).IsMulRightInvariant := by
  unfold rot left; infer_instance

variable {H}
local notation "iso" => Unitary.linearIsometryEquiv

@[local fun_prop] private theorem slow_rot {X : Type*} [PseudoMetricSpace X]
    {u : X → G} {x : X → H} (hu : Slow u) (hx : Slow x) :
    Slow (fun p => iso (u p) (x p)) := by
  have h : Slow (fun g : G => g.val) :=
    Slow.of_lipschitz isometry_subtype_coe.lipschitzWith
  exact (h.comp hu).clm_apply hx

private theorem rot_eq (f : H → ℝ) (hf : Slow f) (x y : H) (he : ‖x‖ = ‖y‖) :
    av (rot H) (fun g => f (iso g x)) =
      av (rot H) (fun g => f (iso g y)) := by
  obtain ⟨k,hk⟩ := (iso).surjective (ℝ ∙ (x - y))ᗮ.reflection
  have hx : iso k x = y := hk ▸ Submodule.reflection_sub he
  rw [← av_comp (measurePreserving_mul_right (rot H) k) (fun g => f (iso g x))]
  refine av_congr fun g => ?_
  rw [map_mul]
  change f (iso g (iso k x)) = _
  rw [hx]

variable (H)

/-- Unit sphere. -/
public abbrev Dir (V : Type*) [NormedAddCommGroup V] :=
  ↥(Metric.sphere (0 : V) 1)

public theorem dir_norm {V : Type*} [NormedAddCommGroup V] (x : Dir V) : ‖x.val‖ = 1 := by
  simp

public theorem slow_dir {V : Type*} [NormedAddCommGroup V] :
    Slow (fun x : Dir V => x.val) :=
  Slow.of_lipschitz isometry_subtype_coe.lipschitzWith

variable [Nontrivial H]

private local instance : Nonempty (Dir H) :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

private def act (g : G) : Dir H :=
  ⟨iso g (Classical.ofNonempty : Dir H),
    by rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map, dir_norm]⟩

variable [MeasurableSpace H] [BorelSpace H]

private theorem meas_act : Measurable (act H) :=
  Measurable.subtype_mk ((slow_rot (by fun_prop) (by fun_prop)).measurable)

/-- Uniform angular probability. -/
public def angles : Measure (Dir H) :=
  (rot H).map (act H)

public instance : IsProbabilityMeasure (angles H) :=
  (Measure.isProbabilityMeasure_map_iff (meas_act H).aemeasurable).mpr inferInstance

variable {H}

private theorem av_angles (f : H → ℝ) (hf : Slow f) :
    av (angles H) (fun x => f x.val) =
      av (rot H) (fun g => f (iso g (Classical.ofNonempty : Dir H))) := by
  have h : MeasurePreserving (act H) (rot H) (angles H) := ⟨meas_act H,rfl⟩
  exact (av_comp h _ (hf.comp slow_dir)).symm

public theorem frame_av {ι : Type*} [Fintype ι] (f : H → ℝ)
    (b : OrthonormalBasis ι ℝ H) {c : ℝ}
    (h : ∀ b' : OrthonormalBasis ι ℝ H, ∑ i, f (b' i) ≤ c)
    (hf : Slow f := by fun_prop) :
    Fintype.card ι * av (angles H) (fun x => f x.val) ≤ c := by
  have h' (g : G) : ∑ i, f (iso g (b i)) ≤ c := by
    simpa using h (b.map (iso g))
  have eq (i : ι) : av (rot H) (fun g => f (iso g (b i))) =
      av (angles H) (fun x => f x.val) := by
    rw [av_angles f hf]
    exact rot_eq f hf _ _ (by rw [dir_norm, b.norm_eq_one])
  simpa only [av_sum, eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    using av_le (μ := rot H) h'

private theorem angular (f : H → ℝ) (hf : Slow f)
    (hom : ∀ {r : ℝ}, 0 ≤ r → ∀ x, f (r • x) = r^4 * f x) :
    av (stdGaussian H) f = av (stdGaussian H) (fun x => ‖x‖^4) *
      av (angles H) (fun x => f x.val) := by
  have e₁ (x : H) : av (rot H) (fun g => f (iso g x)) =
      ‖x‖^4 * av (angles H) (fun y => f y.val) := by
    rw [av_angles f hf, rot_eq f hf x (‖x‖ • (Classical.ofNonempty : Dir H).val)
      (by rw [norm_smul, dir_norm, mul_one, norm_norm])]
    simp_rw [map_smul, hom (norm_nonneg _), av_const_mul]
  have e₂ (g : G) : av (stdGaussian H) (fun x => f (iso g x)) = av (stdGaussian H) f :=
    av_comp ⟨(iso g).continuous.measurable,stdGaussian_map _⟩ f hf
  simpa only [e₁,e₂,av_const,av_mul_const] using
    av_swap (μ := rot H) (ν := stdGaussian H) (fun g x => f (iso g x))

end Angular

variable {ι : Type*} [Fintype ι]

private theorem toLp_std :
    MeasurePreserving (toLp 2) (white ι) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ⟨by fun_prop,map_pi_eq_stdGaussian⟩

public theorem norm_sq_dot (x : EuclideanSpace ℝ ι) :
    ‖x‖^2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

public theorem white_radial [Nonempty ι] (f : EuclideanSpace ℝ ι → ℝ)
    (hom : ∀ {r : ℝ}, 0 ≤ r → ∀ x, f (r • x) = r^4 * f x)
    (hf : Slow f := by fun_prop) :
    av (white ι) (fun x => f (toLp 2 x)) =
      ((Fintype.card ι : ℝ) + 2) * Fintype.card ι *
      av (angles (EuclideanSpace ℝ ι)) (fun x => f x.val) := by
  rw [av_comp toLp_std f hf, angular f hf hom, ← av_comp toLp_std (fun x => ‖x‖^4)]
  simp_rw [show 4 = 2*2 from rfl, pow_mul, norm_sq_dot]
  exact congrArg (· * _) (av_white_dot_sq ι)

/-! ## A small translation -/

local notation "std" => gaussianReal 0 1

private theorem std_sq : av std (fun x => x^2) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  rw [Slow.av_eq (by fun_prop : Slow (fun x : ℝ => x^2))]
  simpa using h

private theorem pdfInt (m : ℝ) (f : ℝ → ℝ) (hf : Slow f) :
    Integrable (fun x => gaussianPDFReal m 1 x • f x) := by
  have h : Integrable f (gaussianReal m 1) := hf.integrable
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [toReal_gaussianPDF] using h

private theorem translate_scalar {s B : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (f : ℝ → ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hf : Slow f) :
    av std f ≤ av std (fun x => f (x+s)) + 2*s*B := by
  let g x := f x - s*B*(1 + x^2)
  have hg : Slow g := by unfold g; fun_prop
  have mp : MeasurePreserving (fun x => x+s) std (gaussianReal s 1) :=
    ⟨by fun_prop, by rw [gaussianReal_map_add_const, zero_add]⟩
  have le : av std g ≤ av std (fun x => f (x+s)) := by
    rw [av_comp mp f hf, hg.av_eq, hf.av_eq,
      integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_mono (pdfInt _ _ hg) (pdfInt _ _ hf) fun x => ?_
    have density : gaussianPDFReal s 1 x =
        gaussianPDFReal 0 1 x * Real.exp (s*x - s^2/2) := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [smul_eq_mul, smul_eq_mul, density, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg ..)
    have e : -(s*(1+x^2)) + 1 ≤ Real.exp (s*x-s^2/2) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      cash [sq_nonneg (x+1/2)]
    cash [h x] unfold [g]
  unfold g at le
  rw [av_sub,av_const_mul,av_add,av_const,std_sq] at le
  cash

private theorem av_dot_lm (q : ι → ℝ) (l : (ι → ℝ) →ₗ[ℝ] ℝ) :
    av (white ι) (fun x => l x * (q ⬝ᵥ x)) = l q := by
  classical
  have v : av (white ι) (fun x => (q ⬝ᵥ x) • x) = q := by
    ext i
    simp [av_apply, dotProduct, Finset.sum_mul, mul_assoc, av_white_mul]
  conv_rhs => rw [← v, ← av_lm]
  refine av_congr fun x => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem resample (q : ι → ℝ) (hq : q ⬝ᵥ q = 1) :
    MeasurePreserving
      (fun z => z.1 + (z.2 - (q ⬝ᵥ z.1)) • q)
      ((white ι).prod std) (white ι) := by
  let d : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => q ⬝ᵥ x
      map_add' := dotProduct_add q
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  let r : (ι → ℝ) × ℝ →ₗ[ℝ] ι → ℝ :=
    LinearMap.fst .. + (LinearMap.snd .. - d.comp (LinearMap.fst ..)).smulRight q
  refine gaussian_mp r fun l => ?_
  have hm : av std (fun y => y) = 0 := by
    rw [Slow.av_eq (by fun_prop : Slow (fun y : ℝ => y))]
    simp
  rw [av_fubini _]
  have eq (x y) : l (r (x,y)) ^ 2 =
      l x^2 - (2*l q)*(l x*(q ⬝ᵥ x)) + l q^2*((q ⬝ᵥ x)*(q ⬝ᵥ x)) +
      (2*l q*(l x-l q*(q ⬝ᵥ x))) * y + l q^2*y^2 := by
    change l (x + (y - q ⬝ᵥ x) • q)^2 = _
    rw [map_add,map_smul,smul_eq_mul]
    ring
  have hd : av (white ι) (fun x => (q ⬝ᵥ x)*(q ⬝ᵥ x)) = 1 :=
    (av_dot_lm q d).trans hq
  have eq' (x) : av std (fun y => l (r (x,y)) ^ 2) =
      l x^2 - (2*l q)*(l x*(q ⬝ᵥ x)) + l q^2*((q ⬝ᵥ x)*(q ⬝ᵥ x)) + l q^2 := by
    simp_rw [eq]
    rw [av_add,av_add,av_const,av_const_mul,av_const_mul,hm,std_sq,
      mul_zero,add_zero,mul_one]
  simp_rw [eq']
  rw [av_add,av_add,av_sub,av_const_mul,av_const_mul,av_const,av_dot_lm,hd]
  ring

public theorem translate (q : ι → ℝ) (hq : q ⬝ᵥ q = 1) {s B : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (f : (ι → ℝ) → ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hf : Slow f := by fun_prop) :
    av (white ι) f ≤ av (white ι) (fun x => f (x + s • q)) + 2*s*B := by
  rw [← av_comp (resample q hq) f hf,
    ← av_comp (resample q hq) (fun x => f (x + s • q)), av_fubini _, av_fubini _]
  simp only
  have ht (x : ι → ℝ) :=
    translate_scalar hs hs' (fun y => f (x + (y - q ⬝ᵥ x) • q))
      (fun _ => h _) (by fun_prop)
  have g := av_mono (μ := white ι) ht
  rw [av_add,av_const] at g
  have eq (x : ι → ℝ) (y : ℝ) :
      x + (y+s - q ⬝ᵥ x) • q = x + (y - q ⬝ᵥ x) • q + s • q := by
    rw [add_sub_right_comm,add_smul,add_assoc]
  simp_rw [eq] at g
  exact g

end Probability

open Matrix
open scoped Matrix.Norms.Frobenius

public abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
public abbrev Vect (m : ℕ) := EuclideanSpace ℝ (Fin m)
public abbrev Noise (m : ℕ) := Fin m × Fin m → ℝ

variable {ι H : Type*} [Fintype ι]
variable [NormedAddCommGroup H]
variable {m : ℕ}

public theorem frob_sq (A : Matrix ι ι ℝ) : ‖A‖^2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

public theorem hs_bound [NormedSpace ℝ H] [DecidableEq ι]
    (C : Matrix ι ι ℝ →ₗ[ℝ] H) (A : Matrix ι ι ℝ) :
    ‖C A‖^2 ≤ ‖A‖^2 * ∑ i, ∑ j, ‖C (single i j 1)‖^2 := by
  have e : A = ∑ p : ι × ι, A p.1 p.2 • single p.1 p.2 (1:ℝ) := by
    simpa [Fintype.sum_prod_type, smul_single] using matrix_eq_sum_single A
  conv_lhs => rw [e,map_sum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp_rw [map_smul,norm_smul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq ..).trans_eq ?_
  simp [frob_sq, Fintype.sum_prod_type]

public theorem norm_outer (x : ι → ℝ) : ‖vecMulVec x x‖ = x ⬝ᵥ x := by
  have h : ‖vecMulVec x x‖^2 = (x ⬝ᵥ x)^2 := by
    simp only [frob_sq, vecMulVec_apply, mul_pow, ← Finset.mul_sum,
      ← Finset.sum_mul, dotProduct]
    simp only [sq]
  have : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  exact (sq_eq_sq₀ (norm_nonneg _) this).mp h

@[expose] public def proj (x : Vect m) : Mat m := vecMulVec x.ofLp x.ofLp

public theorem norm_proj (x : Vect m) : ‖proj x‖ = ‖x‖^2 := by
  rw [proj,norm_outer,norm_sq_dot]

public theorem proj_smul (r : ℝ) (x : Vect m) :
    proj (r • x) = r^2 • proj x := by
  ext i j; simp [proj]; ring

public theorem slow_proj : Slow (@proj m) := by
  change Slow (fun x : Vect m => vecMulVecBilin ℝ ℝ x.ofLp x.ofLp)
  fun_prop

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private theorem av_white_lm [DecidableEq ι] (L : (ι → ℝ) →ₗ[ℝ] H) :
    av (white ι) (fun x => ‖L x‖^2) = ∑ i, ‖L (Pi.single i 1)‖^2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact av_white_eq_sum ((LinearMap.BilinMap.toQuadraticMap (innerₗ H)).comp L)

private theorem av_diag_le [DecidableEq ι]
    (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] H) :
    av (white ι) (fun x => ‖B x x‖^2) ≤
      ‖∑ i, B (Pi.single i 1) (Pi.single i 1)‖^2 +
      2 * ∑ i, ∑ j, ‖B (Pi.single i 1) (Pi.single j 1)‖^2 := by
  refine (gaussian_wick_norm_le (white ι) B).trans_eq ?_
  have e : av (white ι) (fun x => B x x) = ∑ i, B (Pi.single i 1) (Pi.single i 1) :=
    av_white_eq_sum (LinearMap.BilinMap.toQuadraticMap B)
  have e' (y) : av (white ι) (fun x => ‖B x y‖^2) =
      ∑ i, ‖B (Pi.single i 1) y‖^2 := av_white_lm (B.flip y)
  rw [e, av_fubini_symm _]
  simp only
  simp_rw [e', av_sum, av_white_lm]

omit [Fintype ι] in
private theorem single_outer [DecidableEq ι] (i j : ι) :
    vecMulVec (Pi.single i (1:ℝ)) (Pi.single j 1) = single i j 1 := by
  ext
  simp [vecMulVec_apply, Pi.single_apply, single, eq_comm, ← ite_and, and_comm]

public theorem white_outer [DecidableEq ι] (C : Matrix ι ι ℝ →ₗ[ℝ] H) :
    av (white ι) (fun x => ‖C (vecMulVec x x)‖^2) ≤
      ‖C 1‖^2 + 2 * ∑ i, ∑ j, ‖C (single i j 1)‖^2 := by
  let B := (vecMulVecBilin ℝ ℝ).compr₂ C
  have eq (i j : ι) : B (Pi.single i 1) (Pi.single j 1) = C (single i j 1) := by
    rw [← single_outer]; rfl
  have e : ∑ i : ι, single i i (1:ℝ) = 1 := by
    ext
    simp [Matrix.sum_apply, single, one_apply, ite_and]
  have h := av_diag_le B
  simp_rw [eq] at h
  rw [← map_sum, e] at h
  exact h

attribute [local fun_prop] slow_proj slow_dir

public theorem angles_bound [NeZero m] (C : Mat m →ₗ[ℝ] H)
    {B : ℝ} (hs : ∑ i, ∑ j, ‖C (single i j 1)‖^2 ≤ (B*m)^2)
    (ht : ‖C 1‖ ≤ B * √m) :
    av (angles (Vect m)) (fun x => ‖C (proj x.val)‖^2) ≤ 3*B^2 := by
  have h : av (white (Fin m)) (fun x => ‖C (proj (toLp 2 x))‖^2) ≤
      (B * √m)^2 + 2 * (B*m)^2 :=
    (white_outer C).trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ht _)
      (mul_le_mul_of_nonneg_left hs (by norm_num)))
  rw [white_radial (fun x => ‖C (proj x)‖^2), Fintype.card_fin,
    mul_pow, Real.sq_sqrt (by positivity)] at h
  · cash [NeZero.ne m]
  · intro r _ x
    rw [proj_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    ring

section Gaussian

@[expose] public def toMat : Noise m →ₗ[ℝ] Mat m where
  toFun z := of fun i j => z (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public theorem toMat_apply (z : Noise m) (i j) : toMat z i j = z (i,j) := rfl

private theorem toMat_single (i j : Fin m) :
    toMat (Pi.single (i,j) 1) = single i j 1 := by
  ext
  simp [toMat_apply, Pi.single_apply, single, eq_comm]

public abbrev noise (m : ℕ) := white (Fin m × Fin m)

@[expose] public def sample (s : ℝ) (z : Noise m) : Mat m :=
  (2 : ℝ) • (1 : Mat m) + s • (toMat z + (toMat z)ᵀ)

private def trans : Mat m →ₗ[ℝ] Mat m := (transposeLinearEquiv ..).toLinearMap

public theorem slow_sample (s : ℝ) : Slow (@sample m s) := by
  change Slow (fun z => _ + s • (toMat z + trans (toMat z)))
  fun_prop

omit [FiniteDimensional ℝ H] in
private theorem avgZ (C : Mat m →ₗ[ℝ] H)
    {R : ℝ} (hr : 0 ≤ R) (hs : ∑ i, ∑ j, ‖C (single i j 1)‖^2 ≤ R^2) :
    av (noise m) (fun z => ‖C (toMat z)‖) ≤ R := by
  refine le_of_sq_le_sq ?_ hr
  refine (sq_av_le (f := fun z => ‖C (toMat z)‖) (by fun_prop)).trans ?_
  refine (av_white_lm (C.comp toMat)).le.trans ?_
  simpa only [Fintype.sum_prod_type, LinearMap.comp_apply, toMat_single] using hs

omit [FiniteDimensional ℝ H] in
public theorem av_sample (C : Mat m →ₗ[ℝ] H)
    {R s : ℝ} (hr : 0 ≤ R) (hs : 0 ≤ s)
    (h : ∑ i, ∑ j, ‖C (single i j 1)‖^2 ≤ R^2) :
    av (noise m) (fun z => ‖C (sample s z)‖) ≤ 2 * ‖C 1‖ + s * (R+R) := by
  have le (z : Noise m) : ‖C (sample s z)‖ ≤
      2 * ‖C 1‖ + s * (‖C (toMat z)‖ + ‖C (trans (toMat z))‖) := by
    rw [sample,map_add,map_smul,map_smul,map_add]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le ..) hs)
  have := @slow_sample m s
  refine (av_mono le).trans ?_
  rw [av_add,av_const,av_const_mul,av_add]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (avgZ C hr h) (avgZ (C.comp trans) hr ?_)) hs)
  change ∑ i, ∑ j, ‖C (single i j 1)ᵀ‖^2 ≤ _
  simp_rw [transpose_single]
  rw [Finset.sum_comm]
  exact h

attribute [local fun_prop] slow_sample

public theorem translate_sample {Q : Mat m} (hsym : Qᵀ = Q) (hone : ‖Q‖ = 1)
    {s t η B : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ η*s) (hη : η ≤ 1)
    (f : Mat m → ℝ) (h : ∀ A, 0 ≤ f A ∧ f A ≤ B)
    (hf : Slow f := by fun_prop) :
    av (noise m) (fun z => f (sample s z)) ≤
      av (noise m) (fun z => f (sample s z + t • Q)) + η*B := by
  let q : Noise m := fun p => Q p.1 p.2
  have hq : q ⬝ᵥ q = 1 := by
    simp only [dotProduct,q,Fintype.sum_prod_type, ← sq, ← frob_sq, hone, one_pow]
  let a := t/(2*s)
  have ha : 0 ≤ a ∧ a ≤ 1 ∧ 2*a ≤ η := by exact ⟨by cash, by cash, by cash⟩
  have eq (z) : sample s (z + a • q) = sample s z + t • Q := by
    rw [sample,sample,map_add,map_smul,show toMat q = Q from rfl,
      transpose_add, transpose_smul, hsym, show t = s*a+s*a from by cash]
    module
  refine (translate q hq ha.1 ha.2.1 _ (fun z => h (sample s z))).trans ?_
  simp_rw [eq]
  cash [h 0]

private def gramEntry (i j : Fin m) : Noise m →ₗ[ℝ] Noise m →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ k, x (k,i) * y (k,j))
    (by simp [add_mul, Finset.sum_add_distrib])
    (by simp [mul_assoc, Finset.mul_sum])
    (by simp [mul_add, Finset.sum_add_distrib])
    (by simp [Finset.mul_sum,mul_left_comm])

private theorem gram_single (i j a b c d : Fin m) :
    gramEntry i j (Pi.single (a,b) 1) (Pi.single (c,d) 1) =
      if b = i then if c = a then if d = j then 1 else 0 else 0 else 0 := by
  simp only [gramEntry, LinearMap.mk₂_apply, Pi.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · by_cases h : b = i
    · simp [h, eq_comm, ← ite_and]
    · simp [h, Ne.symm h]
  · intro k _ hk; simp [hk]
  · simp

private theorem gram_le (i j : Fin m) :
    av (noise m) (fun z => ((toMat z)ᵀ * toMat z) i j ^ 2) ≤
      (if i = j then (m : ℝ)^2 else 0) + 2*m := by
  change av (noise m) (fun z => gramEntry i j z z ^ 2) ≤ _
  simpa [Fintype.sum_prod_type, gram_single, apply_ite (· ^ 2)]
    using av_diag_le (gramEntry i j)

private theorem fourth (m : ℕ) :
    av (noise m) (fun z => ‖(toMat z)ᵀ * toMat z‖^2) ≤ 3*m^3 := by
  simp_rw [frob_sq,av_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => gram_le i j).trans ?_
  simp [Finset.sum_add_distrib]
  cash

public def bad (s : ℝ) (z : Noise m) := 16*s^4*‖(toMat z)ᵀ * toMat z‖^2

public theorem bad_nn (s : ℝ) (z : Noise m) : 0 ≤ bad s z := by
  unfold bad; positivity

public theorem slow_bad (s : ℝ) : Slow (@bad m s) := by
  change Slow (fun z => _ * ‖trans (toMat z) * toMat z‖^2)
  fun_prop

public theorem av_bad (m : ℕ) (s : ℝ) :
    av (noise m) (bad s) ≤ 48*s^4*m^3 := by
  unfold bad; rw [av_const_mul]; cash [fourth m]

end Gaussian

/-! ## Spectral -/

variable (b : OrthonormalBasis (Fin m) ℝ (Vect m))

/-- Matrix diagonal in the given basis. -/
@[expose] public def diagonalIn : (Fin m → ℝ) →ₗ[ℝ] Mat m where
  toFun a := ∑ i, a i • proj (b i)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

public theorem diagIn_mulVec (a : Fin m → ℝ) (i : Fin m) :
    diagonalIn b a *ᵥ (b i).ofLp = a i • (b i).ofLp := by
  have e (j) : (b j).ofLp ⬝ᵥ (b i).ofLp = if i = j then 1 else 0 := by
    rw [← b.inner_eq_ite, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [diagonalIn, proj, sum_mulVec, smul_mulVec, vecMulVec_mulVec, e, apply_ite]

private theorem diagIn_ext (a : Fin m → ℝ) (A : Mat m)
    (h : ∀ i, A *ᵥ (b i).ofLp = a i • (b i).ofLp) :
    diagonalIn b a = A := by
  refine toEuclideanLin.injective (b.toBasis.ext fun i => ?_)
  exact congrArg (toLp 2) ((diagIn_mulVec b a i).trans (h i).symm)

public theorem diagIn_one : diagonalIn b 1 = 1 := by
  apply diagIn_ext; simp

public theorem diagIn_single (i : Fin m) (t : ℝ) :
    diagonalIn b (Pi.single i t) = t • proj (b i) := by
  simp [diagonalIn, Pi.single_apply]

public theorem diagIn_symm (a : Fin m → ℝ) :
    (diagonalIn b a)ᵀ = diagonalIn b a := by
  simp [diagonalIn, proj, transpose_sum]

public theorem diagIn_norm (a : Fin m → ℝ) {s : ℝ} (h : ∀ i, |a i| ≤ s) :
    ‖diagonalIn b a‖ ≤ s * m := by
  calc
    _ ≤ ∑ i, ‖a i • proj (b i)‖ := norm_sum_le ..
    _ ≤ ∑ _ : Fin m, s := Finset.sum_le_sum fun i _ => by
      rw [norm_smul,norm_proj,b.norm_eq_one,one_pow,mul_one]
      exact h i
    _ = _ := by simp [mul_comm]

private theorem dot_sq_le (x y : Fin m → ℝ) :
    (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private theorem sandwich (Z : Mat m) (x : Fin m → ℝ) (hx : x ⬝ᵥ x = 1) :
    (x ⬝ᵥ (Z *ᵥ x))^2 ≤ ‖Z‖^2 := by
  refine (dot_sq_le x _).trans ?_
  rw [hx,one_mul,frob_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := dot_sq_le (Z i) x
  rw [hx,mul_one] at h
  simpa only [mulVec, dotProduct,sq] using h

private theorem fourth_bound (Z : Mat m) (x : Fin m → ℝ) (hx : x ⬝ᵥ x = 1) :
    (x ⬝ᵥ (Z *ᵥ x))^4 ≤ ‖Zᵀ * Z‖^2 := by
  have h := dot_sq_le x (Z *ᵥ x)
  rw [hx,one_mul] at h
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  have k := sandwich (Zᵀ * Z) x hx
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at k
  exact k

private theorem sample_bound (s : ℝ) (z : Noise m) (x : Fin m → ℝ) (hx : x ⬝ᵥ x = 1) :
    (x ⬝ᵥ (sample s z *ᵥ x) - 2)^4 ≤ bad s z := by
  rw [sample, add_mulVec, smul_mulVec, smul_mulVec, add_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, hx, dotProduct_add,
    dotProduct_mulVec x (toMat z)ᵀ, vecMul_transpose, dotProduct_comm (_ *ᵥ _),
    smul_eq_mul, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourth_bound (toMat z) x hx)
    (show 0 ≤ 16*s^4 by positivity))
  exact le_of_eq (by ring)

public theorem sample_good (s : ℝ) (z : Noise m) (h : bad s z ≤ 1) :
    ∃ (b : OrthonormalBasis (Fin m) ℝ (Vect m)) (a : Fin m → ℝ),
      sample s z = diagonalIn b a ∧ ∀ i, a i ∈ Set.Icc 1 4 := by
  have sym : (sample s z).IsHermitian := by
    simp [sample, IsHermitian, add_comm]
  let b := sym.eigenvectorBasis
  let a := sym.eigenvalues
  have eig (i) : sample s z *ᵥ (b i).ofLp = a i • (b i).ofLp :=
    sym.mulVec_eigenvectorBasis i
  refine ⟨b,a,(diagIn_ext b a _ eig).symm,fun i => ?_⟩
  have hx : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
    rw [← norm_sq_dot,b.norm_eq_one,one_pow]
  have le := (sample_bound s z _ hx).trans h
  rw [eig,dotProduct_smul,hx,smul_eq_mul,mul_one] at le
  have : |a i - 2| ≤ 1 := by
    by_contra! gt
    have lt : 1 < |a i - 2| ^ 4 := one_lt_pow₀ gt (by decide)
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul] at lt
    exact lt.not_ge le
  constructor <;> cash only [this]

end OAI.NumberTheory.BSD.GFrame.Perturb
