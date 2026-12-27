module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Rotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Mixer

/-!
# Weighted Bessel families and their Gaussian power sums
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

open ProbabilityTheory Matrix
open scoped RealInnerProductSpace

variable {J I : Type} [Fintype J] [Fintype I]
local notation "E" => EuclideanSpace ℝ J

structure Contractive (M : Matrix J J ℝ) : Prop where
  psd : M.PosSemidef
  bound (x : E) : varForm M x ≤ ‖x‖ ^ 2

/-- Weighted frame estimates to be applied both in signal and Fourier coordinates. -/
structure Frame (J I : Type) [Fintype J] [Fintype I] (N : ℝ) where
  v : I → EuclideanSpace ℝ J
  w : I → ℝ
  nonneg (i : I) : 0 ≤ w i
  mass : ∑ i, w i ≤ 16/3
  raw : 1 ≤ ∑ i, w i
  row (i : I) : ‖v i‖^2 ≤ 2
  bessel (x : EuclideanSpace ℝ J) :
    ∑ i, w i * ⟪v i,x⟫^2 ≤ (4/N) * ‖x‖^2

variable {N : ℝ} (F : Frame J I N)

namespace Frame

def stat (d : ℕ) (x : E) := ∑ i, F.w i * ⟪F.v i,x⟫^d

private def grad (d : ℕ) (x : E) :=
  ∑ i, (F.w i * (d * ⟪F.v i,x⟫^(d-1))) • F.v i

theorem stat_cont (d : ℕ) : Continuous (F.stat d) := by
  unfold stat
  fun_prop

theorem stat_nonneg {d : ℕ} (hd : Even d) (x : E) : 0 ≤ F.stat d x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (F.nonneg i) (hd.pow_nonneg _)

theorem stat_lp (μ : Measure E) [IsGaussian μ] (d : ℕ) : AllLp μ (F.stat d) :=
  allLp_sum fun _ => (allLp_const _).mul ((allLp_inner _).pow d)

private lemma pow_stat {d : ℕ} (hd : Even d) (x : E) (k : ℕ) :
    F.stat d x ^ k ≤ (16/3)^k * F.stat (d*k) x := by
  have p := lt_of_lt_of_le zero_lt_one F.raw
  have h := (convexOn_pow k).map_centerMass_le (p := fun i => ⟪F.v i,x⟫^d)
    (fun i _ => F.nonneg i) p (fun _ _ => mem_Ici.mpr (hd.pow_nonneg _))
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply, ← pow_mul] at h
  rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  refine h.trans ?_
  have l := F.stat_nonneg (hd.mul_right k) x
  exact mul_le_mul (pow_le_pow_left₀ p.le F.mass k)
    (mul_le_of_le_one_left l (inv_le_one_of_one_le₀ F.raw))
    (mul_nonneg (inv_nonneg.mpr p.le) l) (by positivity)

private lemma field_eq (d : ℕ) (x y : E) :
    ⟪F.grad d x,y⟫ =
      ∑ i, F.w i * ((d * ⟪F.v i,x⟫^(d-1)) * ⟪F.v i,y⟫) := by
  simp only [grad, sum_inner, real_inner_smul_left, mul_assoc]

open ContinuousLinearMap in
private lemma along (d : ℕ) :
    Along (F.stat d) (fun z => ⟪F.grad d z.1,z.2⟫) := by
  intro z θ
  simp only [stat, field_eq]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ (HasDerivAt.pow ?_ d)
  simp only [rotation_apply, inner_add_right, real_inner_smul_right]
  exact ((Real.hasDerivAt_cos θ).mul_const _).add ((Real.hasDerivAt_sin θ).mul_const _)

private lemma field_lp (μ : Measure E) [IsGaussian μ] (d : ℕ) :
    AllLp (μ.prod μ) (fun z => ⟪F.grad d z.1,z.2⟫) := by
  simp_rw [field_eq]
  exact allLp_sum fun _ => (allLp_const _).mul (((allLp_const _).mul
    (((allLp_inner _).comp measurePreserving_fst).pow _)).mul
    ((allLp_inner _).comp measurePreserving_snd))

private lemma field_bound (d : ℕ) (x y : E) :
    ⟪F.grad d x,y⟫^2 ≤
      (4*d^2/N) * F.stat (2*(d-1)) x * ‖y‖^2 := by
  have r := mul_nonneg (sq_nonneg (d:ℝ)) (F.stat_nonneg (even_two_mul (d-1)) x)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (F.bessel y) r).trans (le_of_eq (by ring)))
  rw [field_eq, stat, Finset.mul_sum _ _ ((d:ℝ)^2)]
  simp only [pow_mul']
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => by have := F.nonneg i; positivity)
    (fun i _ => mul_nonneg (F.nonneg _) (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))

private lemma grad_bound (hN : 0 < N) (d : ℕ) (x : E) :
    ‖F.grad d x‖^2 ≤ (4*d^2/N) * F.stat (2*(d-1)) x := by
  rcases eq_or_lt_of_le (sq_nonneg ‖F.grad d x‖) with h|h
  · rw [← h]
    exact mul_nonneg (by positivity) (F.stat_nonneg (even_two_mul _) x)
  refine le_of_mul_le_mul_right ?_ h
  conv_lhs => rw [← sq, ← real_inner_self_eq_norm_sq]
  exact F.field_bound _ _ _

end Frame

variable [DecidableEq J] {M : Matrix J J ℝ}
local notation "Gμ" => multivariateGaussian 0 M

theorem moment (hM : M.PosSemidef) (k : ℕ) (v : E) :
    (∫ y, ⟪v,y⟫^(2*k) ∂Gμ) = pairs k * varForm M v ^ k := by
  rw [projected_power hM, moments_gaussianReal, Real.coe_toNNReal _ (varForm_nonneg hM v)]

namespace Frame

def mean (M : Matrix J J ℝ) (d : ℕ) :=
  ∫ x, F.stat d x ∂multivariateGaussian 0 M

theorem mean_nonneg (M : Matrix J J ℝ) {d : ℕ} (hd : Even d) :
    0 ≤ F.mean M d :=
  integral_nonneg (F.stat_nonneg hd)

theorem mean_eq (hM : M.PosSemidef) (k : ℕ) :
    F.mean M (2*k) = ∑ i, F.w i * (pairs k * varForm M (F.v i)^k) := by
  rw [mean]
  simp only [stat]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, moment hM]
  · exact fun _ _ => ((allLp_inner _).pow _).integrable.const_mul _

theorem mean_le (hM : Contractive M) (k : ℕ) :
    F.mean M (2*k) ≤ 16/3 * (pairs k * 2^k) := by
  have := pairs_nonneg k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right F.mass (by positivity))
  rw [mean_eq F hM.psd, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := F.nonneg i
  have := varForm_nonneg hM.psd (F.v i)
  gcongr
  exact (hM.bound _).trans (F.row i)

theorem mean_four_le (hM : Contractive M) :
    F.mean M 4 ≤ 64 :=
  (F.mean_le hM 2).trans (by norm_num [pairs])

private lemma moment_field (hM : Contractive M) (hN : 0 < N) (d k : ℕ) (x : E) :
    (∫ y, ⟪F.grad d x,y⟫^(2*k) ∂Gμ) ≤
      (pairs k * (4*d^2/N)^k * (16/3)^k) * F.stat (2*((d-1)*k)) x := by
  rw [moment hM.psd, ← mul_assoc 2, mul_assoc, mul_assoc]
  have v := pow_le_pow_left₀ (varForm_nonneg hM.psd _)
    ((hM.bound _).trans (F.grad_bound hN d x)) k
  rw [mul_pow] at v
  exact mul_le_mul_of_nonneg_left (v.trans (mul_le_mul_of_nonneg_left
    (F.pow_stat (even_two_mul _) x k) (by positivity))) (pairs_nonneg _)

/-- A concentration constant independent of the frame and dimension. -/
def fluct (d k : ℕ) :=
  (Real.pi/2)^(2*k) * ((pairs k * (4*d^2)^k * (16/3)^k) *
    (16/3 * (pairs ((d-1)*k) * 2^((d-1)*k))))

theorem fluct_nonneg (d k : ℕ) : 0 ≤ fluct d k := by
  have := pairs_nonneg k
  have := pairs_nonneg ((d-1)*k)
  unfold fluct
  positivity

theorem concentration (hM : Contractive M) (hN : 0 < N) (d k : ℕ) :
    (∫ x, (F.stat d x - F.mean M d)^(2*k) ∂Gμ) ≤ fluct d k / N^k := by
  have g := F.field_lp Gμ d
  refine (rotation_bound (even_two_mul k) integral_id_multivariateGaussian
    (F.stat_lp Gμ d) ?_ g (F.along d)).trans ?_
  · simp only [field_eq]
    fun_prop
  have h := integral_mono ((g.pow (2*k)).integrable.integral_prod_left)
    ((F.stat_lp Gμ _).integrable.const_mul _) (F.moment_field hM hN d k)
  rw [integral_const_mul] at h
  have := pairs_nonneg k
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (F.mean_le hM _) (by positivity))) (by positivity)).trans ?_
  rw [fluct, div_pow (4*(d:ℝ)^2)]
  exact le_of_eq (by ring)

end Frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
