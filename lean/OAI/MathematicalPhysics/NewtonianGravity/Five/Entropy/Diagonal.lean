module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Information.Diagonal
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Wave
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Entropy

open MeasureTheory Set OAI.MathematicalPhysics.NewtonianGravity.Four.Information
open scoped ENNReal FastNormed FastWave

/-! ## Eigenbasis and entropy -/

section

open Module InnerProductSpace Real

variable {I : Type*} [Fintype I]

variable {X : Type*} [MeasurableSpace X]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Index type of an orthonormal basis of the eigenspace for `z`. -/
abbrev eigenIdx (ρ : H →L[ℂ] H) (z : ℂ) : Type _ :=
  (exists_hilbertBasis ℂ (End.eigenspace ρ.toLinearMap z)).choose

/-- von Neumann entropy of a density operator, in nats, defined by summing
`- x log x` over eigenvalues with multiplicity. For positive operators the
eigenvalues are real; for non-eigenvalues the index type contributes no terms.
The definition allows entropy `∞`. Only intended on positive trace-one operators. -/
def entropy (ρ : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i : Σ z : ℂ, eigenIdx ρ z, ENNReal.ofReal (-(i.1.re * log i.1.re))

lemma exists_eigenbasis {ρ : H →L[ℂ] H} (hc : IsCompactOperator ρ)
    (hs : ρ.toLinearMap.IsSymmetric) :
    ∃ b : HilbertBasis (Σ z : ℂ, eigenIdx ρ z) ℂ H, ∀ i, ρ (b i) = i.1 • b i := by
  let E := End.eigenspace ρ.toLinearMap
  let e (z) : HilbertBasis (eigenIdx ρ z) ℂ (E z) :=
    (exists_hilbertBasis ℂ (E z)).choose_spec.choose
  let f (i : Σ z, eigenIdx ρ z) : H := e i.1 i.2
  have hf : Orthonormal ℂ f := by
    refine ⟨fun i ↦ (e i.1).orthonormal.1 i.2, ?_⟩
    rintro ⟨z, i⟩ ⟨w, j⟩ h
    rcases eq_or_ne z w with rfl | hzw
    · exact (e z).orthonormal.2 (fun h' ↦ h (congrArg _ h'))
    · exact hs.orthogonalFamily_eigenspaces hzw _ _
  let S := Submodule.span ℂ (range f)
  have hd : Sᗮ = ⊥ := by
    apply le_bot_iff.mp
    rw [← S.orthogonal_closure,
      ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs]
    refine Submodule.orthogonal_le (iSup_le fun z x hx ↦ ?_)
    refine S.isClosed_topologicalClosure.mem_of_tendsto
      ((E z).subtypeL.hasSum ((e z).hasSum_repr ⟨x, hx⟩)) ?_
    exact Filter.Eventually.of_forall fun _ ↦ S.le_topologicalClosure <|
      S.sum_mem fun i _ ↦ S.smul_mem _ (Submodule.subset_span ⟨⟨z, i⟩, rfl⟩)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hf hd, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact fun i ↦ End.mem_eigenspace_iff.mp (e i.1 i.2).property

lemma entropy_idempotent {ρ : H →L[ℂ] H} (hc : IsCompactOperator ρ)
    (hs : ρ.toLinearMap.IsSymmetric) (hi : IsIdempotentElem ρ) : entropy ρ = 0 := by
  obtain ⟨b, hb⟩ := exists_eigenbasis hc hs
  unfold entropy
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  have he : ρ (ρ (b i)) = ρ (b i) := congrArg (· (b i)) hi.eq
  rw [hb, map_smul, hb, smul_smul] at he
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp
    (smul_left_injective ℂ (b.orthonormal.ne_zero i) he) with h | h <;>
    simp only [h, Complex.zero_re, Complex.one_re, log_one, zero_mul, mul_zero, neg_zero,
      ENNReal.ofReal_zero]

/-! ## Reduced density operator

For a pure state `ψ`, write `ψ y` for the vector on subsystem A at fixed position
`y` of subsystem B. The reduced density is the integral of the outer products.
-/

def reduced (μ : Measure X) (ψ : X → H) : H →L[ℂ] H :=
  ∫ y, rankOne ℂ (ψ y) (ψ y) ∂μ

private lemma integral_mem {μ : Measure X} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S : Submodule ℝ E) (hs : IsClosed (S : Set E))
    {f : X → E} (hf : Integrable f μ) (hm : ∀ x, f x ∈ S) : (∫ x, f x ∂μ) ∈ S := by
  have he (z) : S.mkQL z = 0 ↔ z ∈ S := Submodule.Quotient.mk_eq_zero _
  rw [← he, ← S.mkQL.integral_comp_comm hf]
  simp only [(he _).mpr (hm _), integral_zero]

variable {μ : Measure X} {ψ : X → H}

omit [CompleteSpace H] in
private lemma rankOne_integrable (hψ : MemLp ψ 2 μ) :
    Integrable (fun y ↦ rankOne ℂ (ψ y) (ψ y)) μ := by
  have hc : Continuous (fun x : H ↦ rankOne ℂ x x) := by
    simp_rw [rankOne_def']
    rw [show ContinuousLinearMap.toSpanSingleton ℂ =
      ⇑(ContinuousLinearMap.toSpanSingletonLIE ℂ H) from rfl]
    exact Continuous.clm_comp (ContinuousLinearMap.toSpanSingletonLIE ℂ H).continuous
      (innerSL ℂ).continuous
  refine hψ.norm.integrable_sq.mono' (hc.comp_aestronglyMeasurable hψ.aestronglyMeasurable) (ae_of_all _ ?_)
  simp only [norm_rankOne, sq, le_refl, implies_true]

lemma reduced_compact (hψ : MemLp ψ 2 μ) : IsCompactOperator (reduced μ ψ) := by
  refine integral_mem ((compactOperator (RingHom.id ℂ) H H).restrictScalars ℝ)
    isClosed_setOfPred_isCompactOperator (rankOne_integrable hψ) ?_
  intro x
  change IsCompactOperator (rankOne ℂ (ψ x) (ψ x))
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (ψ x))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (ψ x))

omit [CompleteSpace H] in
lemma reduced_apply (hψ : MemLp ψ 2 μ) (x : H) :
    reduced μ ψ x = ∫ y, inner ℂ (ψ y) x • ψ y ∂μ :=
  ContinuousLinearMap.integral_apply (rankOne_integrable hψ) x

lemma reduced_inner (hψ : MemLp ψ 2 μ) (x : H) :
    inner ℂ x (reduced μ ψ x) = ((∫ y, ‖inner ℂ x (ψ y)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hi := rankOne_integrable hψ
  rw [reduced, ContinuousLinearMap.integral_apply hi, ← integral_complex_ofReal,
    ← integral_inner (hi.apply_continuousLinearMap _)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [inner_right_rankOne_apply]
  rw [← inner_conj_symm (ψ y) x, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma reduced_sym (hψ : MemLp ψ 2 μ) : (reduced μ ψ).toLinearMap.IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro x
  rw [inner_conj_symm, ← inner_conj_symm ((reduced μ ψ).toLinearMap x) x,
    ContinuousLinearMap.coe_coe, reduced_inner hψ, Complex.conj_ofReal]

open TopologicalSpace

variable {J : Type*}

omit [CompleteSpace H] in
private lemma index_countable [SeparableSpace H] {e : J → H} (he : Orthonormal ℂ e) :
    Countable J := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (e i) (1 / 2))
    ?_ (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  intro i j h
  apply Metric.ball_disjoint_ball
  have hle := norm_inner_le_norm (𝕜 := ℂ) (e i) (e i - e j)
  rw [inner_sub_right, he.2 h, sub_zero, inner_self_eq_norm_sq_to_K,
    he.1, one_mul] at hle
  rw [dist_eq_norm]
  simpa only [RCLike.ofReal_one, one_pow, norm_one, add_halves] using hle

omit [CompleteSpace H] in
lemma reduced_hasSum [SeparableSpace H] (b : HilbertBasis J ℂ H) (hψ : MemLp ψ 2 μ) :
    HasSum (fun i ↦ ∫ y, ‖inner ℂ (b i) (ψ y)‖ ^ 2 ∂μ) (∫ y, ‖ψ y‖ ^ 2 ∂μ) := by
  have := index_countable b.orthonormal
  let c (i : J) (y : X) := ‖inner ℂ (b i) (ψ y)‖ ^ 2
  have hs (y) : HasSum (fun i ↦ c i y) (‖ψ y‖ ^ 2) := by
    simpa only [HilbertBasis.repr_apply_apply, ENNReal.toReal_ofNat,
      Real.rpow_two, LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num) (b.repr (ψ y))
  simp only [integral_eq_setToFun]
  refine hasSum_setToFun_of_dominated_convergence _ c ?_ ?_
    (ae_of_all _ fun y ↦ (hs y).summable) ?_ (ae_of_all _ hs)
  · exact fun i ↦ ((innerSL ℂ (b i)).continuous.norm.pow 2).comp_aestronglyMeasurable hψ.aestronglyMeasurable
  · exact fun _ ↦ ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).le
  · exact hψ.norm.integrable_sq.congr (ae_of_all _ fun y ↦ (hs y).tsum_eq.symm)

/-- Discard at most `T` probabilities. The residual mass times `log T`
gives an entropy lower bound. -/
private lemma discard {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : HasSum p 1)
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ s : Finset J, (s.card : ℝ) ≤ T ∧
      ENNReal.ofReal (log T * (1 - ∑ j ∈ s, p j)) ≤
        ∑' j, ENNReal.ofReal (-(p j * log (p j))) := by
  classical
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hf := Filter.mem_cofinite.mp
    (hs.summable.tendsto_cofinite_zero (Iio_mem_nhds (inv_pos.mpr ht)))
  let s := hf.toFinset
  have hs' j : j ∈ s ↔ T⁻¹ ≤ p j := by
    simp only [s, Finite.mem_toFinset, mem_compl_iff, mem_preimage, mem_Iio, not_lt]
  refine ⟨s, ?_, ?_⟩
  · have hle : (s.card : ℝ) / T ≤ 1 := calc
      _ = ∑ _j ∈ s, T⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ j ∈ s, p j := Finset.sum_le_sum (fun j hj ↦ (hs' j).mp hj)
      _ ≤ 1 := (hs.summable.sum_le_tsum s (fun j _ ↦ hp j)).trans_eq hs.tsum_eq
    exact (div_le_one ht).mp hle
  · have hbig : HasSum (fun j ↦ if j ∈ s then p j else 0) (∑ j ∈ s, p j) := by
      rw [← Finset.sum_congr (g := p) (f := fun j ↦ if j ∈ s then p j else 0)
        rfl (fun j hj ↦ ite_eq_left hj)]
      exact hasSum_sum_of_ne_finset_zero (fun _ hj ↦ ite_eq_right hj)
    have htail := (hs.sub hbig).mul_left (log T)
    rw [← htail.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ htail.summable]
    · refine ENNReal.tsum_le_tsum fun j ↦ ?_
      split
      · rw [sub_self, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
      · rename_i hj
        rw [sub_zero]
        apply ENNReal.ofReal_le_ofReal
        rcases (hp j).eq_or_lt with h | h
        · rw [← h, mul_zero, zero_mul, neg_zero]
        have hle := log_le_log h (le_of_not_ge (mt (hs' j).mpr hj))
        rw [log_inv] at hle
        rw [mul_comm, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (by simpa only [neg_neg] using neg_le_neg hle) (hp j)
    · intro j
      apply mul_nonneg (log_nonneg hT)
      split
      · exact sub_nonneg.mpr le_rfl
      · exact sub_nonneg.mpr (hp j)

omit [CompleteSpace H] in
private lemma cutoff_error {e : J → H} (he : Orthonormal ℂ e) (s : Finset J) (x : H) :
    ‖x - ∑ j ∈ s, inner ℂ (e j) x • e j‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ j ∈ s, ‖inner ℂ (e j) x‖ ^ 2 := by
  let y := ∑ j ∈ s, inner ℂ (e j) x • e j
  have h0 : inner ℂ y (x - y) = 0 := by
    unfold y; rw [sum_inner]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_left, inner_sub_right, he.inner_right_sum _ hj, sub_self, mul_zero]
  change ‖x - y‖ ^ 2 = _
  apply Complex.ofReal_injective
  have hi (v : H) : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
  rw [Complex.ofReal_sub, ← hi, inner_sub_left, h0, sub_zero, inner_sub_right, hi,
    Complex.ofReal_sum]
  congr 1
  unfold y; rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [inner_smul_right, ← inner_conj_symm x, Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [CompleteSpace H] in
private lemma cutoff_bound {e : J → H} (he : Orthonormal ℂ e) (s : Finset J)
    (P : H →L[ℂ] H) (hP : ∀ v, ‖P v‖ ^ 2 ≤ ‖v‖ ^ 2) (x : H) :
    ‖P x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 - ∑ j ∈ s, ‖inner ℂ (e j) x‖ ^ 2) +
      2 * (∑ j ∈ s, ‖P (e j)‖ ^ 2) * ‖x‖ ^ 2 := by
  let y := ∑ j ∈ s, inner ℂ (e j) x • e j
  have hy : ‖P y‖ ^ 2 ≤ ‖x‖ ^ 2 * (∑ j ∈ s, ‖P (e j)‖ ^ 2) := by
    have hu : ‖P y‖ ≤ ∑ j ∈ s, ‖inner ℂ (e j) x‖ * ‖P (e j)‖ := by
      unfold y
      rw [map_sum]
      simpa only [map_smul, norm_smul] using
        norm_sum_le s (fun j ↦ P (inner ℂ (e j) x • e j))
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_right (he.sum_inner_products_le _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  rw [← cutoff_error he]
  have hxy := norm_add_le (P (x - y)) (P y)
  rw [← map_add, sub_add_cancel] at hxy
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hxy 2, hy, hP (x - y),
    sq_nonneg (‖P (x - y)‖ - ‖P y‖)]

section Witness

variable (hψ : MemLp ψ 2 μ) (hn : (∫ y, ‖ψ y‖ ^ 2 ∂μ) = 1)
  (P : I → H →L[ℂ] H) (hP : ∀ x, ∑ i, ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2)
  {B : I → Set X} (hB : ∀ i, MeasurableSet (B i))
  (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
  {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hcard : (Fintype.card I : ℝ) = T ^ 2)
  (hdiag : ∀ i, r ≤ ∫ y in B i, ‖P i (ψ y)‖ ^ 2 ∂μ)

include hψ hn hP hB hd hT hr hcard hdiag

omit [CompleteSpace H] in
private lemma finite_tail {e : J → H} (he : Orthonormal ℂ e) {s : Finset J}
    (hs : (s.card : ℝ) ≤ T) {err : X → ℝ} (hi : Integrable err μ)
    (h0 : ∀ y, 0 ≤ err y)
    (he' : ∀ᵐ y ∂μ, ‖ψ y‖ ^ 2 - ∑ j ∈ s, ‖inner ℂ (e j) (ψ y)‖ ^ 2 ≤ err y) :
    T ^ 2 * (log T * r) / 4 - 2 ≤ log T * ∫ y, err y ∂μ := by
  have hi0 := hψ.norm.integrable_sq
  have hl := log_nonneg hT
  let b i := ∑ j ∈ s, ‖P i (e j)‖ ^ 2
  let c i := ∫ y in B i, ‖ψ y‖ ^ 2 ∂μ
  have hb i : 0 ≤ b i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc i : 0 ≤ c i := integral_nonneg fun _ ↦ sq_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_setIntegral_le hi h0 hB hd) hl)
  rw [Finset.mul_sum]
  refine diagonalEstimate (zero_le_one.trans hT) (mul_nonneg hl hr) hcard _ b c
    (fun _ ↦ mul_nonneg hl (integral_nonneg h0)) hb hc ?_ ?_ ?_
  · unfold b
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ ↦ hP (e j)).trans ?_
    simpa only [he.1, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hs
  · exact (sum_setIntegral_le hi0 (fun _ ↦ sq_nonneg _) hB hd).trans_eq hn
  · intro i
    have hu (x) : ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      (Finset.single_le_sum (f := fun i ↦ ‖P i x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans (hP x)
    have h : r ≤ 2 * (∫ y in B i, err y ∂μ) + 2 * b i * c i := by
      unfold c
      rw [← integral_const_mul, ← integral_const_mul (2 * b i),
        ← integral_add (hi.restrict.const_mul _) (hi0.restrict.const_mul _)]
      refine (hdiag i).trans (integral_mono_ae ((P i).comp_memLp' hψ).norm.integrable_sq.restrict
        ((hi.restrict.const_mul _).add (hi0.restrict.const_mul _)) ?_)
      filter_upwards [ae_restrict_of_ae he'] with y hy
      exact (cutoff_bound he s (P i) hu _).trans
        (add_le_add (mul_le_mul_of_nonneg_left hy zero_le_two) le_rfl)
    est [h, hl, log_le_self (zero_le_one.trans hT), hb i, hc i]

/-- Entanglement witness. `P i` are measurements on one side `H`; `B i` are position
events on the other side. On a joint pure state `ψ`, if every one of the
`T²` diagonal pairs has probability at least `r`, the entropy of the reduced
density operator on the first side is at least `T² * (log T * r) / 4 - 2`. -/
lemma diagonal_entropy [SeparableSpace H] :
    ENNReal.ofReal (T ^ 2 * (log T * r) / 4 - 2) ≤ entropy (reduced μ ψ) := by
  obtain ⟨e, he⟩ := exists_eigenbasis (reduced_compact hψ) (reduced_sym hψ)
  have hp (j) : j.1.re = ∫ y, ‖inner ℂ (e j) (ψ y)‖ ^ 2 ∂μ := by
    have h := reduced_inner hψ (e j)
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1,
      RCLike.ofReal_one, one_pow, mul_one] at h
    exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
  unfold entropy
  simp_rw [hp]
  have hsum := reduced_hasSum e hψ
  rw [hn] at hsum
  obtain ⟨s, hs, hlo⟩ := discard (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum hT
  refine (ENNReal.ofReal_le_ofReal ?_).trans hlo
  have hi j : Integrable (fun y ↦ ‖inner ℂ (e j) (ψ y)‖ ^ 2) μ :=
    ((innerSL ℂ (e j)).comp_memLp' hψ).norm.integrable_sq
  have hi' := integrable_finsetSum s (fun j _ ↦ hi j)
  rw [← hn, ← integral_finsetSum s (fun j _ ↦ hi j),
    ← integral_sub hψ.norm.integrable_sq hi']
  exact finite_tail hψ hn P hP hB hd hT hr hcard hdiag e.orthonormal hs
    (hψ.norm.integrable_sq.sub hi')
    (fun _ ↦ sub_nonneg.mpr (e.orthonormal.sum_inner_products_le _))
    (ae_of_all _ fun _ ↦ le_rfl)

omit [CompleteSpace H] in
lemma diagonal_error {k : ℕ} (hk : (k : ℝ) ≤ T) (v : Fin k → H)
    {φ : X → H} (hφ : MemLp φ 2 μ)
    (hm : ∀ᵐ y ∂μ, ψ y - φ y ∈ Submodule.span ℂ (range v)) :
    T ^ 2 * (log T * r) / 4 - 2 ≤ log T * ∫ y, ‖φ y‖^2 ∂μ := by
  let S := Submodule.span ℂ (range v)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range _)
  let b := stdOrthonormalBasis ℂ S
  let e j := (b j : H)
  have he : Orthonormal ℂ e := b.orthonormal
  refine finite_tail hψ hn P hP hB hd hT hr hcard hdiag he (s := Finset.univ) ?_
    hφ.norm.integrable_sq (fun _ ↦ sq_nonneg _) ?_
  · rw [Finset.card_univ, Fintype.card_fin]
    refine le_trans (Nat.cast_le.mpr ?_) hk
    simpa [S, Set.finrank] using finrank_range_le_card (R := ℂ) v
  · filter_upwards [hm] with y hy
    have h := congrArg S.subtype (b.sum_repr' ⟨_, hy⟩)
    rw [map_sum] at h
    change ∑ j, inner ℂ (e j) (ψ y - φ y) • e j = ψ y - φ y at h
    simp only [inner_sub_right, sub_smul, Finset.sum_sub_distrib] at h
    rw [← cutoff_error he, sub_eq_sub_iff_sub_eq_sub.mp h.symm, cutoff_error he]
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end Witness
end

open Filter TopologicalSpace

section Slice

variable {X Y Z : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]

open Classical in
/-- Slice of `ψ` at fixed second-subsystem position `y`, using volume-preserving
coordinates `e : Z ≃ᵐ Y × X`. -/
def slice (e : Z ≃ᵐ Y × X) (ψ : Wave Z) (y : Y) : Wave X :=
  if h : MemLp (fun x ↦ ψ (e.symm (y, x))) 2 volume then h.toLp _ else 0

private lemma aes_of_dist {H : Type*} [MetricSpace H] [SeparableSpace H]
    {f : Y → H} (hf : ∀ v, AEMeasurable (fun y ↦ dist (f y) v) volume) :
    AEStronglyMeasurable f volume := by
  borelize H
  have hb : IsTopologicalBasis {s : Set H | ∃ v r, s = Metric.ball v r} := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨_, _, rfl⟩; exact Metric.isOpen_ball
    · intro x s hx hs
      obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hs x hx
      exact ⟨_, ⟨_, _, rfl⟩, Metric.mem_ball_self hr, h⟩
  apply AEMeasurable.aestronglyMeasurable
  apply NullMeasurable.aemeasurable
  rw [BorelSpace.measurable_eq (α := H), hb.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨v, r, rfl⟩
  change NullMeasurableSet {y | dist (f y) v < r} volume
  exact nullMeasurableSet_lt (hf v) aemeasurable_const

variable {e : Z ≃ᵐ Y × X} (he : MeasurePreserving e) (ψ : Wave Z)
include he

private lemma split_integrable :
    Integrable (fun p ↦ ‖ψ (e.symm p)‖ ^ 2) (volume.prod volume) :=
  he.symm.integrable_comp_of_integrable ψ.integrable_sq

variable [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]

lemma slice_ae : ∀ᵐ y, slice e ψ y =ᵐ[volume] fun x ↦ ψ (e.symm (y, x)) := by
  filter_upwards [(split_integrable he ψ).prod_right_ae] with y hy
  have hm : Measurable (fun x ↦ ψ (e.symm (y, x))) :=
    (ψ.measurable.comp e.symm.measurable).comp measurable_prodMk_left
  rw [slice, dite_eq_left ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hy)]
  exact MemLp.coeFn_toLp _

private lemma slice_norm_sq_ae :
    (fun y ↦ ‖slice e ψ y‖ ^ 2) =ᵐ[volume] fun y ↦ ∫ x, ‖ψ (e.symm (y, x))‖ ^ 2 :=
  (slice_ae he ψ).mono fun _ hy ↦ Wave.norm_sq_of_ae _ hy

lemma slice_memLp [SeparableSpace (Wave X)] : MemLp (slice e ψ) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (aes_of_dist ?_)).mpr
    ((split_integrable he ψ).integral_prod_left.congr (slice_norm_sq_ae he ψ).symm)
  intro v
  have hm : StronglyMeasurable (fun y ↦ ∫ x, ‖ψ (e.symm (y, x)) - v x‖ ^ 2) :=
    (((ψ.measurable.comp e.symm.measurable).sub
      (v.measurable.comp measurable_snd)).norm.pow_const 2).stronglyMeasurable.integral_prod_right'
  refine hm.measurable.sqrt.aemeasurable.congr ?_
  filter_upwards [slice_ae he ψ] with y hy
  rw [dist_eq_norm, ← Wave.norm_sq_of_ae (slice e ψ y - v) _,
    Real.sqrt_sq (norm_nonneg _)]
  exact (Lp.coeFn_sub _ _).trans (hy.sub (EventuallyEq.refl ..))

lemma slice_norm_sq : (∫ y, ‖slice e ψ y‖ ^ 2) = ‖ψ‖ ^ 2 := by
  rw [integral_congr_ae (slice_norm_sq_ae he ψ), ψ.norm_sq]
  exact (integral_prod _ (split_integrable he ψ)).symm.trans
    (he.symm.integral_comp' (fun z ↦ ‖ψ z‖ ^ 2))

omit he in
lemma sqLaw_real {s : Set Z} (hs : MeasurableSet s) :
    (sqLaw ψ).real s = ∫ z in s, ‖ψ z‖ ^ 2 := by
  rw [measureReal_def, sqLaw_apply ψ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ψ.integrable_sq.restrict.1).symm

lemma sqLaw_rectangle {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (sqLaw ψ).real (e ⁻¹' (B ×ˢ A)) =
      ∫ y in B, ‖onSet A (slice e ψ y)‖ ^ 2 := by
  rw [sqLaw_real _ (e.measurable (hB.prod hA))]
  calc
    _ = ∫ p in B ×ˢ A, ‖ψ (e.symm p)‖ ^ 2 ∂volume.prod volume := by
      simpa only [e.symm_apply_apply] using!
        he.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ ‖ψ (e.symm p)‖ ^ 2) (B ×ˢ A)
    _ = _ := by
      rw [setIntegral_prod _ (split_integrable he ψ).integrableOn]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (slice_ae he ψ)] with y hy
      rw [norm_onSet_sq hA, sqLaw_real _ hA]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hy] with x hx
      rw [hx]

/-- A sum of `k` (possibly zero) product vectors, in split coordinates. -/
def LowRank (e : Z ≃ᵐ Y × X) (k : ℕ) (χ : Wave Z) : Prop :=
  ∃ (u : Fin k → Wave Y) (v : Fin k → Wave X),
    ∀ᵐ p ∂volume.prod volume, χ (e.symm p) = ∑ i, u i p.1 * v i p.2

private lemma lowRank_span {k : ℕ} {χ : Wave Z} (h : LowRank e k χ) :
    ∃ v : Fin k → Wave X, ∀ᵐ y,
      slice e ψ y - slice e (ψ - χ) y ∈ Submodule.span ℂ (range v) := by
  obtain ⟨u, v, h⟩ := h
  refine ⟨v, ?_⟩
  have hs := he.symm.quasiMeasurePreserving.ae (Lp.coeFn_sub ψ χ)
  filter_upwards [slice_ae he ψ, slice_ae he (ψ - χ),
    Measure.ae_ae_of_ae_prod hs, Measure.ae_ae_of_ae_prod h] with y h₁ h₂ h₃ h₄
  have heq : slice e ψ y - slice e (ψ - χ) y = ∑ i, u i y • v i := by
    apply Lp.ext
    refine (Lp.coeFn_sub _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm)
    filter_upwards [h₁, h₂, h₃, h₄, ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul (u i y) (v i))]
      with x a b c d f
    rw [Pi.sub_apply, a, b, c, Pi.sub_apply, d, sub_sub_cancel, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ (f i).symm)
  rw [heq]
  exact Submodule.sum_mem _ (fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _)))

/-- Joint entropy and rank-distance lower bounds at scale `T`. -/
structure Bounds (T r : ℝ) (entropy : ℝ≥0∞) (rank : ℕ → Wave Z → Prop)
    (ψ : Wave Z) : Prop where
  entropy_lb : ENNReal.ofReal (T ^ 2 * (Real.log T * r) / 4 - 2) ≤ entropy
  error_lb {k : ℕ} {χ : Wave Z} : (k : ℝ) ≤ T → rank k χ →
    T ^ 2 * (Real.log T * r) / 4 - 2 ≤ Real.log T * ‖ψ - χ‖^2
variable [SeparableSpace (Wave X)]

lemma slice_entropy_diagonal {I : Type*} [Fintype I] (hn : ‖ψ‖ = 1)
    {A : I → Set X} {B : I → Set Y}
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (dA : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (dB : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hcard : (Fintype.card I : ℝ) = T ^ 2)
    (h : ∀ i, r ≤ (sqLaw ψ).real (e ⁻¹' (B i ×ˢ A i))) :
    Bounds T r (entropy (reduced volume (slice e ψ))) (LowRank e) ψ := by
  have hn' : (∫ y, ‖slice e ψ y‖^2) = 1 := by rw [slice_norm_sq he ψ, hn, one_pow]
  let P i := onSet (A i)
  have hd i : r ≤ ∫ y in B i, ‖P i (slice e ψ y)‖^2 :=
    (h i).trans_eq (sqLaw_rectangle he ψ (hA i) (hB i))
  have hp (x : Wave X) : ∑ i, ‖P i x‖^2 ≤ ‖x‖^2 := by
    unfold P
    simp only [norm_onSet_sq (hA _) x, sqLaw_real x (hA _)]
    exact (sum_setIntegral_le x.integrable_sq (fun _ ↦ sq_nonneg _) hA dA).trans_eq x.norm_sq.symm
  refine ⟨diagonal_entropy (slice_memLp he ψ) hn' P hp hB dB hT hr hcard hd, ?_⟩
  intro k χ hk hχ
  obtain ⟨v, hv⟩ := lowRank_span he ψ hχ
  rw [← slice_norm_sq he (ψ - χ)]
  exact diagonal_error (slice_memLp he ψ) hn' P hp hB dB hT hr hcard hd hk v
    (slice_memLp he _) hv
omit he [SFinite (volume : Measure Y)] in
private lemma entropy_product {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {φ : Y → H} (hm : MemLp φ 2) {v : H} (hv : ‖v‖ = 1)
    {g : Y → ℂ} (hg : (∫ y, ‖g y‖ ^ 2) = 1)
    (h' : ∀ᵐ y, φ y = g y • v) : entropy (reduced volume φ) = 0 := by
  have hr (x) : reduced volume φ x = inner ℂ v x • v := calc
    _ = ∫ y, ((‖g y‖ ^ 2 : ℝ) : ℂ) • (inner ℂ v x • v) := by
      rw [reduced_apply hm]
      apply integral_congr_ae
      filter_upwards [h'] with y hy
      rw [hy, inner_smul_left, smul_smul, mul_right_comm, mul_comm _ (g y),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, ← smul_smul]
    _ = _ := by
      rw [integral_smul_const, integral_complex_ofReal, hg, Complex.ofReal_one, one_smul]
  refine entropy_idempotent (reduced_compact hm) (reduced_sym hm) ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change reduced volume φ (reduced volume φ x) = _
  rw [hr x, map_smul, hr v, inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one,
    one_pow, one_smul]

lemma slice_entropy_product {v : Wave X} (hv : ‖v‖ = 1)
    {g : Y → ℂ} (hg : (∫ y, ‖g y‖ ^ 2) = 1)
    (h : ∀ᵐ y, ∀ᵐ x, ψ (e.symm (y, x)) = g y * v x) :
    entropy (reduced volume (slice e ψ)) = 0 := by
  apply entropy_product (slice_memLp he ψ) hv hg
  filter_upwards [slice_ae he ψ, h] with y hy hy'
  exact Lp.ext ((hy.trans hy').trans (Lp.coeFn_smul (g y) v).symm)

end Slice

variable {ι : Type*} [Fintype ι]

section Product

variable {X Z : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)] [MeasureSpace Z]
  {q : Z ≃ᵐ (ι → X)} (hq : MeasurePreserving q)
  (v : ι → Wave X)

lemma product_memLp : MemLp (fun x : ι → X ↦ ∏ i, v i (x i)) 2 := by
  have hm : Measurable (fun x : ι → X ↦ ∏ i, v i (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ (v i).measurable.comp (measurable_pi_apply i)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun i x ↦ ‖v i x‖ ^ 2) (fun i ↦ (v i).integrable_sq)

include hq

private lemma product_norm_sq :
    (∫ z, ‖∏ i, v i (q z i)‖ ^ 2) = ∏ i, ‖v i‖ ^ 2 := by
  rw [hq.integral_comp' (fun x ↦ ‖∏ i, v i (x i)‖ ^ 2)]
  simp only [norm_prod, ← Finset.prod_pow, Wave.norm_sq]
  exact integral_fintype_prod_volume_eq_prod (fun i x ↦ ‖v i x‖ ^ 2)

/-- Tensor product wave function. -/
def product : Wave Z :=
  ((product_memLp v).comp_measurePreserving hq).toLp _

lemma product_ae : product hq v =ᵐ[volume] fun z ↦ ∏ i, v i (q z i) :=
  ((product_memLp v).comp_measurePreserving hq).coeFn_toLp

lemma norm_product (hv : ∀ i, ‖v i‖ = 1) : ‖product hq v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Wave.norm_sq_of_ae _ (product_ae hq v), product_norm_sq hq]
  simp only [hv, one_pow, Finset.prod_const_one]

end Product

section Cut

open Classical

variable {X Z : Type*} [MeasureSpace X] [MeasureSpace Z]
  (q : Z ≃ᵐ (ι → X)) (S : Set ι)

def split : Z ≃ᵐ ({i // i ∉ S} → X) × ({i // i ∈ S} → X) :=
  (q.trans (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ X) (· ∈ S))).trans
    MeasurableEquiv.prodComm

/-- Entanglement entropy across particle cut `S`, in nats. Intended for unit
wave functions with volume-preserving position coordinates `q`. Uses the
partial trace onto `S` by integrating over positions in `Sᶜ`. -/
def cutEntropy (ψ : Wave Z) : ℝ≥0∞ :=
  entropy (reduced volume (slice (split q S) ψ))

variable [SigmaFinite (volume : Measure X)] {q} (hq : MeasurePreserving q)
include hq

lemma split_preserving : MeasurePreserving (split q S) :=
  (hq.trans (volume_preserving_piEquivPiSubtypeProd _ _)).trans Measure.measurePreserving_swap

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

variable [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]

lemma cutEntropy_diagonal {I : Type*} [Fintype I] {ψ : Wave Z} (hn : ‖ψ‖ = 1)
    (A : ι → I → Set X) (hA : ∀ k i, MeasurableSet (A k i))
    (dA : ∀ k, Pairwise (fun i j ↦ Disjoint (A k i) (A k j)))
    {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hcard : (Fintype.card I : ℝ) = T ^ 2)
    (h : ∀ i, r ≤ (sqLaw ψ).real {z | ∀ k, q z k ∈ A k i})
    (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    Bounds T r (cutEntropy q S ψ) (LowRank (split q S)) ψ := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hc
  unfold cutEntropy
  have he := split_preserving S hq
  exact slice_entropy_diagonal he ψ hn
    (A := fun i ↦ (fun x ↦ x ⟨a, ha⟩) ⁻¹' A a i)
    (B := fun i ↦ (fun x ↦ x ⟨b, hb⟩) ⁻¹' A b i)
    (fun _ ↦ measurable_pi_apply _ (hA _ _)) (fun _ ↦ measurable_pi_apply _ (hA _ _))
    (fun _ _ ne ↦ (dA a ne).preimage _) (fun _ _ ne ↦ (dA b ne).preimage _)
    hT hr hcard (fun i ↦ (h i).trans (measureReal_mono (fun z hz ↦ ⟨hz b, hz a⟩)))

lemma cutEntropy_product (v : ι → Wave X) (hv : ∀ i, ‖v i‖ = 1) :
    cutEntropy q S (product hq v) = 0 := by
  let e := split q S
  have he : MeasurePreserving e := split_preserving S hq
  let a (i : {i // i ∈ S}) := v i
  let b (i : {i // i ∉ S}) := v i
  let f (x : _ → X) := ∏ i, a i (x i)
  let g (y : _ → X) := ∏ i, b i (y i)
  have ha : MeasurePreserving (MeasurableEquiv.refl ({i // i ∈ S} → X)) := .id _
  have hb : MeasurePreserving (MeasurableEquiv.refl ({i // i ∉ S} → X)) := .id _
  have hn := norm_product ha a (fun _ ↦ hv _)
  have h : product hq v =ᵐ[volume] fun z ↦ g (e z).1 * f (e z).2 := by
    filter_upwards [product_ae hq v] with z hz
    rw [hz, mul_comm]
    exact (Fintype.prod_subtype_mul_prod_subtype (· ∈ S) _).symm
  refine slice_entropy_product he (product hq v) hn (g := g) ?_ ?_
  · exact (product_norm_sq hb b).trans (by simp only [b, hv, one_pow, Finset.prod_const_one])
  · have hs : ∀ᵐ p ∂volume.prod volume, product hq v (e.symm p) = g p.1 * f p.2 := by
      filter_upwards [he.symm.quasiMeasurePreserving.ae h] with p hp
      rw [hp, e.apply_symm_apply]
    filter_upwards [Measure.ae_ae_of_ae_prod hs] with y hy
    filter_upwards [hy, product_ae ha a] with x hx hx'
    exact hx.trans (congrArg _ hx'.symm)

end Cut

section Tensor

open Measure Real WithLp

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma gaussian_volume : (∫ x : E, exp (-π * ‖x‖ ^ 2)) = 1 := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos, div_self pi_pos.ne', Real.one_rpow]

private lemma eq_volume {μ : Measure E} [IsAddHaarMeasure μ]
    (h : (∫ x : E, exp (-π * ‖x‖ ^ 2) ∂μ) = 1) : μ = volume := by
  have hc := isAddLeftInvariant_eq_smul μ volume
  rw [hc, integral_smul_nnreal_measure, gaussian_volume, NNReal.smul_def, smul_eq_mul,
    mul_one] at h
  rw [hc, NNReal.coe_injective (a₂ := 1) h, one_smul]

variable (ι) in
lemma preserving_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → E)) := by
  let e := MeasurableEquiv.toLp 2 (ι → E)
  have : IsAddHaarMeasure (Measure.map e volume) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)).symm.isAddHaarMeasure_map volume
  refine ⟨e.measurable, eq_volume _ (μ := Measure.map e volume) ?_⟩
  rw [integral_map_equiv]
  simp only [e, MeasurableEquiv.coe_toLp, PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (fun x : E ↦ exp (-π * ‖x‖ ^ 2)), gaussian_volume,
    one_pow]

variable {E}

/-- Many-particle wave function obtained by tensoring the local states. -/
def tensor (v : ι → Wave E) : Wave (PiLp 2 (fun _ : ι ↦ E)) :=
  product (preserving_toLp ι E).symm v

lemma tensor_ae (v : ι → Wave E) : tensor v =ᵐ[volume] fun x ↦ ∏ i, v i (x i) :=
  product_ae (preserving_toLp ι E).symm v

lemma norm_tensor (v : ι → Wave E) (hv : ∀ i, ‖v i‖ = 1) : ‖tensor v‖ = 1 :=
  norm_product (preserving_toLp ι E).symm v hv

/-- Entanglement entropy in the lab, in nats, for a unit wave function. -/
def entanglement (S : Set ι) (ψ : Wave (PiLp 2 (fun _ : ι ↦ E))) : ℝ≥0∞ :=
  cutEntropy (MeasurableEquiv.toLp 2 (ι → E)).symm S ψ

lemma entanglement_tensor (S : Set ι) (v : ι → Wave E) (hv : ∀ i, ‖v i‖ = 1) :
    entanglement S (tensor v) = 0 :=
  cutEntropy_product S (preserving_toLp ι E).symm v hv

open Classical in
/-- A sum of `k` products across the cut. Factors live on the two blocks
of particle coordinates with product volume. -/
def HasRank (S : Set ι) (k : ℕ) (ψ : Wave (PiLp 2 (fun _ : ι ↦ E))) : Prop :=
  LowRank (split (MeasurableEquiv.toLp 2 (ι → E)).symm S) k ψ
end Tensor

end OAI.MathematicalPhysics.NewtonianGravity.Five.Entropy
