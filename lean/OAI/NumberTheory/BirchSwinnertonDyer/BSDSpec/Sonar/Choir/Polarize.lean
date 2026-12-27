module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Mixer

/-!
# Positive semidefiniteness and mixed moments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open Matrix ProbabilityTheory
open scoped RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J]
variable (P : Profile) (X : I → Voice)

/-! ## Overlap and Gram -/

theorem overlap_comm (q : Pitch) (u v : ℝ) :
    overlap P q u v = overlap P q v u := by
  rw [overlap, overlap]
  congr 1
  exact integral_congr_ae (.of_forall (fun _ => mul_right_comm ..))

theorem psd_of_varForm {M : Matrix J J ℝ} (hm : ∀ i j, M j i = M i j)
    (h : ∀ x, 0 ≤ varForm M x) : M.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    rw [conjTranspose_apply, star_trivial]
    exact hm i j
  · intro x
    rw [star_trivial]
    exact h (WithLp.toLp 2 x)

section
variable (a : J → I → ℂ) {q : Pitch} (hq : q.Valid)

private def modulate (q : Pitch) (u : J → ℝ) (x : EuclideanSpace ℝ J) (t : ℝ) :
    EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j => psi P q (t-u j) * x j

include hq

private lemma varForm_integral (u : J → ℝ) (x : EuclideanSpace ℝ J) :
    varForm (S P X a q u) x =
      (∫ t, t * varForm (G X a) (modulate P q u x t)) / q.L := by
  have e (t : ℝ) : t * varForm (G X a) (modulate P q u x t) =
      ∑ i, ∑ j, (t * psi P q (t-u i) * psi P q (t-u j)) * (x i * G X a i j * x j) := by
    rw [varForm_eq]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp [modulate]
    ring
  simp_rw [e]
  rw [varForm_eq, integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum, Finset.sum_div]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [integral_mul_const, S, of_apply, overlap]
      ring
    · exact fun _ _ => (overlap_int P hq ..).mul_const _
  · exact fun _ _ => integrable_finsetSum _ (fun _ _ => (overlap_int P hq ..).mul_const _)

theorem S_pos (hg : (G X a).PosSemidef)
    {u : J → ℝ} (hu : ∀ j, u j ∈ q.range) : (S P X a q u).PosSemidef := by
  apply psd_of_varForm
  · intro i j
    have e := hg.isHermitian.apply i j
    rw [star_trivial] at e
    rw [S, of_apply, of_apply, overlap_comm, e]
  · intro x
    rw [varForm_integral P X a hq]
    refine div_nonneg (integral_nonneg (fun t => ?_)) hq.L_pos.le
    rcases le_or_gt 0 t with ht|ht
    · exact mul_nonneg ht (varForm_nonneg hg _)
    have z : modulate P q u x t = 0 := by
      ext j
      change psi P q (t-u j) * x j = 0
      rw [show psi P q (t-u j) = 0 from by_contra (fun h =>
        (psi_support P hq (hu j) h).1.not_gt (by linarith [hq.L_pos])), zero_mul]
    simp [z, varForm_eq]

end

/-! ## Polarization -/

section
variable {α : Type*} (f : α → ℝ)

private def fold (s : Finset α) (n : ℕ) :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^t.card * (∑ i ∈ t, -f i)^n

private lemma lower (a b : ℝ) (n : ℕ) :
    a^n - (b + a)^n =
      -∑ i ∈ Finset.range n, a^i * (b^(n-i) * n.choose i) := by
  rw [add_comm, add_pow, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_assoc]
  abel

private lemma fold_insert [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s) (n : ℕ) :
    fold f (insert a s) n =
      -∑ i ∈ Finset.range n, fold f s i * ((-f a)^(n-i) * n.choose i) := by
  unfold fold
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have h : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
  rw [Finset.card_insert_of_notMem h, pow_succ, Finset.sum_insert h, mul_neg_one, neg_mul,
    ← sub_eq_add_neg, ← mul_sub, lower, mul_neg, Finset.mul_sum]
  simp_rw [mul_assoc]

private lemma fold_eq (s : Finset α) {n : ℕ} (hn : n ≤ s.card) :
    fold f s n = if n = s.card then n.factorial * ∏ i ∈ s, f i else 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp at hn
    simp [hn, fold]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hn
    have l (k) (hk : k < s.card) : fold f s k = 0 := by rw [ih hk.le, ite_eq_right hk.ne]
    rw [fold_insert f ha, Finset.card_insert_of_notMem ha]
    split
    next he =>
      subst n
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
        ih le_rfl, ite_eq_left rfl, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
        pow_one, Nat.factorial_succ, Nat.cast_mul, Finset.prod_insert ha]
      · ring
      · intro i hi
        rw [l i (Finset.mem_range.mp hi), zero_mul]
    next he =>
      rw [Finset.sum_eq_zero, neg_zero]
      intro i hi
      rw [l i ((Finset.mem_range.mp hi).trans_le (by omega)), zero_mul]

end

section
variable {n : ℕ} (x : Fin n → EuclideanSpace ℝ J) {R : ℝ}

private def corner (R : ℝ) (t : Finset (Fin n)) :=
  R⁻¹ • ∑ i ∈ t, -x i

private lemma corner_small (hR : 0 < R) (hx : ∀ i, ∑ j, |x i j| ≤ R)
    (t : Finset (Fin n)) : ∑ j, |corner x R t j| ≤ (n:ℝ) := by
  simp only [corner, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hR),
    ← Finset.mul_sum]
  rw [inv_mul_le_iff₀ hR]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.neg_apply]
  refine (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs ..)).trans ?_
  rw [Finset.sum_comm]
  simp only [abs_neg]
  refine (Finset.sum_le_sum (fun i _ => hx i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm R]
  have := t.card_le_univ
  rw [Fintype.card_fin] at this
  gcongr

private lemma polarized (z : EuclideanSpace ℝ J) (hR : 0 < R) :
    n.factorial * monomial x z =
      R^n * ∑ t ∈ Finset.univ.powerset, (-1:ℝ)^t.card * ⟪corner x R t,z⟫^n := by
  have f : fold (fun i => ⟪x i,z⟫) Finset.univ n = _ :=
    fold_eq _ _ (by simp)
  rw [ite_eq_left (by simp)] at f
  rw [monomial, ← f, fold, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [mul_left_comm, corner, real_inner_smul_left, ← mul_pow, mul_inv_cancel_left₀ hR.ne',
    sum_inner]
  simp only [inner_neg_left]

private lemma polarized_int {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ J} (hR : 0 < R)
    (hi : ∀ v, Integrable (fun a => ⟪v, f a⟫^n) μ) :
    n.factorial * (∫ a, monomial x (f a) ∂μ) =
      R^n * ∑ t ∈ Finset.univ.powerset,
        (-1:ℝ)^t.card * ∫ a, ⟪corner x R t,f a⟫^n ∂μ := by
  rw [← integral_const_mul]
  simp_rw [polarized x _ hR]
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul]
  · exact fun _ _ => (hi _).const_mul _

end

theorem gaussian_power_int {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsGaussian μ] (n : ℕ) (v : E) :
    Integrable (fun z => ⟪v,z⟫^n) μ := by
  by_cases h : n = 0
  · simp [h]
  have m : MemLp (fun z => ⟪v,z⟫) n μ :=
    (IsGaussian.memLp_id μ n (by simp)).const_inner v
  rw [← integrable_norm_iff (by fun_prop)]
  simp_rw [norm_pow]
  exact m.integrable_norm_pow h

theorem mixed_of_positive
    (pos : ∀ (J : Type) [Fintype J] (a : J → I → ℂ), (G X a).PosSemidef) : Mixed P X := by
  intro k A
  obtain ⟨c,C,hc,hC,m⟩ := scalar_moment P X k A (k+1)
    (le_add_of_nonneg_left (by positivity))
  refine ⟨c,2^k * C,hc,by positivity,
    fun q hq T H hH J _ _ a ha u hu n hn R hR x hx => ?_⟩
  have w := m q hq T H hH J a ha u hu
    (S_pos P X a hq (pos J a) hu) n hn
  have i (v) : Integrable (fun y => ⟪v, full P X a q u y⟫^n) (ordinates T H) := by
    have := full_continuous P X a hq hu
    exact int_ord (by fun_prop)
  have hp := lt_of_lt_of_le zero_lt_one hR
  have fac : (1:ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  refine (le_mul_of_one_le_left (abs_nonneg _) fac).trans ?_
  rw [← abs_of_pos (lt_of_lt_of_le zero_lt_one fac), ← abs_mul, mul_sub,
    polarized_int x hp i, polarized_int (f := fun z => z) x hp (gaussian_power_int _ _),
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (pow_pos hp n),
    mul_comm _ (R^n), mul_assoc, mul_assoc _ C]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have l : (n:ℝ) ≤ k+1 := (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)
  simp only [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (Finset.sum_le_sum (fun t _ => w _ ((corner_small x hp hx t).trans l))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  norm_num

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
