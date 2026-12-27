module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Phase.Wick
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The coefficient score for all linear forms simultaneously
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open scoped ComplexConjugate RealInnerProductSpace NNReal
open Matrix ProbabilityTheory

/-! ## Linearly combining the estimates -/

variable {q : Pitch}

structure Duet (B δ : ℝ) (x y : q.Key → ℂ) (t : ℂ) : Prop where
  left : ∀ k, x k ≠ 0 → q.freq k ≤ q.cap
  small : ∀ v, ∑ j, ‖x (v,j)‖ ≤ B * δ
  diagonal : ‖chord x y - t‖ ≤ B * δ
  bound : ‖chord x y‖ ≤ B

variable {I J : Type} [Fintype I] [Fintype J]

section
variable (a b : I → ℂ)

/-- Contraction with two rows. -/
def along (K : I → I → ℂ) := ∑ i, ∑ j, a i * conj (b j) * K i j

theorem chord_combine {κ : Type} [Fintype κ] (x y : I → κ → ℂ) :
    chord (combine a x) (combine b y) = along a b (fun i j => chord (x i) (y j)) := by
  rw [chord]
  simp_rw [combine, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, along]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [chord, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_mul_mul_comm ..)

theorem along_sub (K L : I → I → ℂ) :
    along a b K - along a b L = along a b (fun i j => K i j - L i j) := by
  simp only [along, mul_sub, Finset.sum_sub_distrib]

theorem norm_along {A B : ℝ} (ha : ∑ i, ‖a i‖ ≤ A) (hb : ∑ i, ‖b i‖ ≤ A)
    (hB : 0 ≤ B) {K : I → I → ℂ} (hK : ∀ i j, ‖K i j‖ ≤ B) :
    ‖along a b K‖ ≤ A^2 * B := by
  have := le_trans (by positivity) ha
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul ha hb (by positivity) this) hB)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [norm_mul, norm_mul, Complex.norm_conj]
  gcongr
  exact hK i j

theorem duet_combine {A B δ : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (ha : ∑ i, ‖a i‖ ≤ A) (hb : ∑ i, ‖b i‖ ≤ A) {x y : I → q.Key → ℂ}
    (K : I → I → ℂ) (h : ∀ i j, Duet B δ (x i) (y j) (K i j)) :
    Duet (A^2 * B) δ (combine a x) (combine b y) (along a b K) where
  left k hk := by
    by_contra hn
    have hz (i) : x i k = 0 := by_contra fun hi => hn ((h i i).left k hi)
    simp [combine,hz] at hk
  small v := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha.trans (le_self_pow₀ hA (by decide)))
      (mul_nonneg hB hd))
    unfold combine
    refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((h i i).small v) (norm_nonneg _)
  diagonal := by
    rw [chord_combine, along_sub, mul_assoc]
    exact norm_along a b ha hb (mul_nonneg hB hd) (fun i j => (h i j).diagonal)
  bound := by
    rw [chord_combine]
    exact norm_along a b ha hb hB (fun i j => (h i j).bound)
end

private lemma variance_eq (a : q.Key → ℂ) :
    Phase.variance a = (chord a a).re / 2 := by
  simp only [Phase.variance, chord, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.re_sum, Complex.ofReal_re, Finset.sum_div]

theorem Duet.score {B δ : ℝ} {a : q.Key → ℂ} {t : ℂ} (h : Duet B δ a a t) :
    Phase.Score B δ a (t.re / 2) where
  support := h.left
  small := h.small
  diagonal := by
    rw [variance_eq, ← sub_div, ← Complex.sub_re, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (half_le_self (abs_nonneg _)).trans ((Complex.abs_re_le_norm _).trans h.diagonal)
  bound := by
    rw [variance_eq]
    exact (div_le_div_of_nonneg_right (Complex.re_le_norm _) (by norm_num)).trans
      ((half_le_self (norm_nonneg _)).trans h.bound)

/-! ## Uniform bounds -/

private lemma exp_cap {c : ℝ} (hc : 0 < c) (hq : q.Valid) :
    Real.exp (-c*q.L) ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hq.L_pos.le)⟩

variable (P : Profile)

private def GoodPair (U V : Voice) (c B : ℝ) : Prop :=
  ∀ ⦃q : Pitch⦄, q.Valid → ∀ u ∈ q.range, ∀ v ∈ q.range,
    Duet B (Real.exp (-c*q.L)) (note P q U u) (note P q V v)
      ((multiplicity U V : ℂ) * overlap P q u v)

private theorem good_pair (U V : Voice) :
    ∀ᶠ B : ℝ in atTop, GoodPair P U V B⁻¹ B := by
  obtain ⟨A,hA,a⟩ := note_small P U
  obtain ⟨c,C,hc,hC,g⟩ := note_diagonal P U V
  obtain ⟨D,_,d⟩ := overlap_bounded P
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop C,
    eventually_ge_atTop (C + (multiplicity U V:ℝ)*D),
    tendsto_inv_atTop_zero.eventually (ge_mem_nhds hc),
    tendsto_inv_atTop_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/64))]
    with B hA' hC' hD' hc' hr'
  intro q hq u hu v hv
  have := hA.trans hA'
  have := hq.L_pos
  refine ⟨fun _ h => (note_support P q hq hu U h).2, ?_, ?_, ?_⟩
  · intro w
    exact (a hq u hu w).trans (by gcongr)
  · exact (g hq u hu v hv).trans (by gcongr)
  · have b := (g hq u hu v hv).trans (mul_le_of_le_one_right hC (exp_cap hc hq).2)
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add b ?_).trans hD')
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (d hq u hu v) (by positivity)

variable (X : I → Voice)

private lemma cook (A : ℝ) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ a : I → ℂ, (∀ i, ‖a i‖ ≤ A) → ∑ i, ‖a i‖ ≤ M :=
  ⟨max 1 (∑ _i : I, A), le_max_left .., fun _ h =>
    le_max_of_le_right (Finset.sum_le_sum (fun i _ => h i))⟩

private theorem notes_duet (A : ℝ) :
    ∃ c B : ℝ, 0 < c ∧ 1 ≤ B ∧
      ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ a b : I → ℂ, (∀ i, ‖a i‖ ≤ A) → (∀ i, ‖b i‖ ≤ A) →
      ∀ u ∈ q.range, ∀ v ∈ q.range,
        Duet B (Real.exp (-c*q.L)) (notes P q X a u) (notes P q X b v)
          (pairing X a b * overlap P q u v) := by
  obtain ⟨M,hM,m⟩ := cook (I := I) A
  have ev : ∀ᶠ B : ℝ in atTop, ∀ i j, GoodPair P (X i) (X j) B⁻¹ B :=
    eventually_all.mpr (fun _ => eventually_all.mpr (fun _ => good_pair ..))
  obtain ⟨B,hB,g⟩ := ((eventually_ge_atTop 1).and ev).exists
  have p := lt_of_lt_of_le zero_lt_one hB
  refine ⟨B⁻¹,M^2 * B,by positivity, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) hB,
    fun q hq a b ha hb u hu v hv => ?_⟩
  rw [show pairing X a b * overlap P q u v =
    along a b (fun i j => (multiplicity (X i) (X j) : ℂ) * overlap P q u v) by
      simp only [pairing, along, Finset.sum_mul, mul_assoc]]
  exact duet_combine a b hM p.le (Real.exp_pos _).le (m a ha) (m b hb) _
    (fun i j => g i j hq u hu v hv)

/-- Matrix pairing in real coordinates. -/
def varForm (M : Matrix J J ℝ) (x : EuclideanSpace ℝ J) : ℝ :=
  x.ofLp ⬝ᵥ M *ᵥ x.ofLp

theorem varForm_nonneg {M : Matrix J J ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ J) :
    0 ≤ varForm M x := by
  simpa [varForm] using hM.dotProduct_mulVec_nonneg x.ofLp

theorem varForm_eq (M : Matrix J J ℝ) (x : EuclideanSpace ℝ J) :
    varForm M x = ∑ i, ∑ j, x i * (M i j * x j) := by
  simp only [varForm, mulVec, dotProduct, Finset.mul_sum]

private lemma varForm_S (q : Pitch) (a : J → I → ℂ) (u : J → ℝ) (x : EuclideanSpace ℝ J) :
    varForm (S P X a q u) x =
      (along (fun j => x j) (fun j => x j)
        (fun i j => pairing X (a i) (a j) * overlap P q (u i) (u j))).re / 2 := by
  simp only [varForm_eq, S, G, of_apply, along, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  simp
  ring

private def track (q : Pitch) (a : J → I → ℂ) (u : J → ℝ) (x : EuclideanSpace ℝ J) :=
  combine (fun j => x j) (fun j => notes P q X (a j) (u j))

private theorem track_score (A R : ℝ) (hR : 1 ≤ R) :
    ∃ c B : ℝ, 0 < c ∧ 1 ≤ B ∧
      ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ (J : Type) [Fintype J],
      ∀ a : J → I → ℂ, (∀ j i, ‖a j i‖ ≤ A) →
      ∀ u : J → ℝ, (∀ j, u j ∈ q.range) →
      ∀ x : EuclideanSpace ℝ J, ∑ j, |x j| ≤ R →
        Phase.Score B (Real.exp (-c*q.L)) (track P X q a u x)
          (varForm (S P X a q u) x) := by
  obtain ⟨c,B,hc,hB,h⟩ := notes_duet P X A
  refine ⟨c,R^2 * B,hc,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hB,
    fun q hq J _ a ha u hu x hx => ?_⟩
  have l : ∑ j, ‖(x j : ℂ)‖ ≤ R := by simpa using hx
  rw [varForm_S]
  exact (duet_combine _ _ hR (zero_le_one.trans hB) (Real.exp_pos _).le l l _
    (fun i j => h hq _ _ (ha i) (ha j) _ (hu i) _ (hu j))).score

omit [Fintype J] in
theorem full_apply (a : J → I → ℂ) (q : Pitch) (u : J → ℝ) (y : ℝ) (j : J) :
    full P X a q u y j = (Z P q (mix X (a j)) (u j) y).re := rfl

private theorem inner_full (hq : q.Valid) (a : J → I → ℂ) {u : J → ℝ}
    (hu : ∀ j, u j ∈ q.range) (x : EuclideanSpace ℝ J) (y : ℝ) :
    ⟪x, full P X a q u y⟫ = (song q (track P X q a u x) y).re := by
  rw [PiLp.inner_apply, track, song_combine, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [full_apply, Z_eq P q X _ hq (hu j)]
  simp [mul_comm]

omit [Fintype J] in
theorem full_continuous (a : J → I → ℂ) (hq : q.Valid) {u : J → ℝ}
    (hu : ∀ j, u j ∈ q.range) : Continuous (full P X a q u) := by
  unfold full
  refine (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).comp (continuous_pi ?_)
  exact fun j => Complex.continuous_re.comp (Z_continuous P q X (a j) hq (hu j))

theorem projection [DecidableEq J] {M : Matrix J J ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ J) :
    (multivariateGaussian 0 M).map (fun z => ⟪x,z⟫) =
      gaussianReal 0 (varForm M x).toNNReal := by
  have v : ProbabilityTheory.variance (innerSL ℝ x) (multivariateGaussian 0 M) =
      varForm M x :=
    (covarianceBilin_self IsGaussian.memLp_two_id x).symm.trans
      (covarianceBilin_multivariateGaussian hM x x)
  change (multivariateGaussian 0 M).map (innerSL ℝ x) = _
  rw [IsGaussian.map_eq_gaussianReal, ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero, v]

theorem projected_power [DecidableEq J] {M : Matrix J J ℝ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ J) (n : ℕ) :
    (∫ z, ⟪x,z⟫^n ∂multivariateGaussian 0 M) =
      ∫ t, t^n ∂gaussianReal 0 (varForm M x).toNNReal := by
  rw [← projection hM, integral_map (by fun_prop) (by fun_prop)]

/-- Scalar version of the mixed moments estimate. -/
theorem scalar_moment (k : ℕ) (A R : ℝ) (hR : 1 ≤ R) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q : Pitch, q.Valid →
      ∀ T H : ℝ, Real.exp (5*k*q.L) ≤ H →
      ∀ (J : Type) [Fintype J] [DecidableEq J],
      ∀ a : J → I → ℂ, (∀ j i, ‖a j i‖ ≤ A) →
      ∀ u : J → ℝ, (∀ j, u j ∈ q.range) →
        (S P X a q u).PosSemidef →
      ∀ n : ℕ, n ≤ k →
      ∀ x : EuclideanSpace ℝ J, ∑ j, |x j| ≤ R →
        |(∫ y, ⟪x, full P X a q u y⟫^n ∂ordinates T H) -
          ∫ z, ⟪x,z⟫^n ∂multivariateGaussian 0 (S P X a q u)| ≤
            C * Real.exp (-c*q.L) := by
  obtain ⟨c,B,hc,hB,t⟩ := track_score P X A R hR
  obtain ⟨C,hC,m⟩ := Phase.song_moment k hB
  refine ⟨c,C,hc,hC,fun q hq T H hH J _ _ a ha u hu hS n hn x hx => ?_⟩
  rw [projected_power hS]
  simp_rw [inner_full P X hq a hu]
  refine m q hq T H hH _ (exp_cap hc hq) _ _ ?_ n hn
  rw [Real.coe_toNNReal _ (varForm_nonneg hS x)]
  exact t hq J a ha u hu x hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
