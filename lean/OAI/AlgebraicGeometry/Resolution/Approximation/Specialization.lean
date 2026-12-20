module

public import OAI.Analysis.Nonarchimedean.PotentArc
public import OAI.RingTheory.LogValuation.Norm
public import OAI.RingTheory.Frobenius.MonomialBound
import OAI.RingTheory.Frobenius.PowerSeries
import OAI.RingTheory.Frobenius.Perturbation
import OAI.Analysis.Nonarchimedean.Tate.Basic

/-!
# Specializing a potent arc to pass finite tests

Truncate the arc on a p-basis of bounded distortion. The resulting perturbation
is uniformly small on the field. Thus the displacement still has supremum one
and we can prescribe finite bounds on the tails. A slight increase in the radius
preserves the strict finite bounds and produces a witness to failure of contraction.

Both conditions are open in the polynomial norms of finitely many coefficients on
the basis. Specializing those norms gives the desired motion over the ground field.
-/

open OAI.RingTheory.LogValuation OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean

namespace OAI.AlgebraicGeometry.Resolution.Approximation.Specialization

open Filter PowerSeries
open scoped Topology

universe u

variable {n p : ℕ}

/-- Motions polynomial on the indicated basis, violating contractivity despite
passing finite tests of contractivity and tail decay past the chosen degree bound. -/
@[expose] public def HasMotionForFiniteTests {K : Type u} [Field K] (w : LogValuation K ℝ)
    (x : Fin n → K) : Prop :=
  ∀ H : Set K, H.Finite → ∀ (N : ℝ) (J : ℕ → ℕ),
    ∃ (σ : K →+* PowerSeries K) (c : ℝ) (d : ℕ),
      (∀ y, constantCoeff (σ y) = y) ∧
      (∀ i j, d < j → coeff j (σ (x i)) = 0) ∧
      (∃ y j, w y < w (coeff j (σ y)) + ↑(j • c)) ∧
      ∀ f ∈ H, ∀ j ≤ J d,
        w (coeff j (σ f)) + ↑(j • c) ≤ w f ∧
        (d < j → w (coeff j (σ f)) + ↑(j • c) + ↑N ≤ w f)

variable {K : Type u} {Ω : Type*} [NormedField K] [NormedField Ω]

/-! ### Tests as open conditions -/

-- Multiplicative estimates represented in the product space of weighted norms.

def testRegion (H : Set K) (M : ℝ) (d N : ℕ) : Set (K → ℕ → ℝ) :=
  {w | ∀ y ∈ H, ∀ j ≤ N,
    y ≠ 0 → 0 < j → w y j < ‖y‖ ∧ (d < j → w y j < M * ‖y‖)}

def violation : Set (K → ℕ → ℝ) :=
  {w | ∃ y j, ‖y‖ < w y j}

variable {H : Set K} {M : ℝ} {d N : ℕ}

noncomputable def weights (a : K →+* PowerSeries Ω) (r : ℝ) (y : K) (j : ℕ) : ℝ :=
  ‖coeff j (a y)‖ * r ^ j

theorem isOpen_testRegion (hH : H.Finite) : IsOpen (testRegion H M d N) := by
  simp only [testRegion, Set.ofPred_forall, Set.ofPred_and]
  refine hH.isOpen_biInter fun y _ => (Set.finite_Iic N).isOpen_biInter fun j _ => ?_
  have hc : Continuous (fun w : K → ℕ → ℝ => w y j) :=
    (continuous_apply j).comp (continuous_apply y)
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    (isOpen_lt hc continuous_const).inter (isOpen_iInter_of_finite fun _ =>
      isOpen_lt hc continuous_const)

theorem isOpen_violation : IsOpen (violation (K := K)) := by
  simp only [violation, Set.ofPred_exists]
  exact isOpen_iUnion fun y => isOpen_iUnion fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp (continuous_apply y))

/-! ### Potency under small perturbations -/

section

variable [IsUltrametricDist Ω] {a b : K →+* PowerSeries Ω} {r q : ℝ}

theorem weights_le (hr : 0 < r) {y : K} {j : ℕ} {D : ℝ}
    (h : ‖coeff j (b y) - coeff j (a y)‖ * r ^ j ≤ D) :
    weights b r y j ≤ max D (weights a r y j) := by
  have hpow := (pow_pos hr j).le
  refine le_trans ?_ (max_le_max h le_rfl)
  unfold weights
  rw [← max_mul_of_nonneg _ _ hpow]
  refine mul_le_mul_of_nonneg_right ?_ hpow
  simpa only [sub_add_cancel] using
    IsUltrametricDist.norm_add_le_max (coeff j (b y) - coeff j (a y)) (coeff j (a y))

variable [Algebra K Ω]

-- Even after a small perturbation, increasing radius must lead to a violation.
theorem violation_of_close (ha : IsPotentArc r a) (hq : q < 1)
    (h : ∀ y j, ‖coeff j (b y) - coeff j (a y)‖ * r ^ j ≤ q * ‖y‖)
    {s : ℝ} (hs : r < s) : weights b s ∈ violation := by
  have hs0 := ha.radius_pos.trans hs
  have hrs : r / s < 1 := (div_lt_one hs0).mpr hs
  obtain ⟨y, j, hj, hv⟩ := ha.exists_displacement_gt _ (max_lt hq hrs)
  refine ⟨y, j, ?_⟩
  by_contra! hlo
  apply hv.not_ge
  rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
  have he := h y j
  rw [norm_sub_rev] at he
  refine (weights_le ha.radius_pos he).trans (max_le_max le_rfl ?_)
  have hr0 : 0 ≤ r / s := (div_pos ha.radius_pos hs0).le
  calc
    weights b r y j = (r / s) ^ j * weights b s y j := by
      unfold weights
      rw [mul_left_comm, ← mul_pow, div_mul_cancel₀ _ hs0.ne']
    _ ≤ (r / s) ^ j * ‖y‖ := mul_le_mul_of_nonneg_left hlo (pow_nonneg hr0 j)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_of_le_one hr0 hrs.le hj) (norm_nonneg _)

end

/-! ### Truncating on the p-basis -/

variable {x : Fin n → K} {A : ℝ}

theorem eventually_weight_le [Algebra K Ω] {r : ℝ} {a : K →+* PowerSeries Ω}
    (ha : IsPotentArc r a) {ε : ℝ} (hε : 0 < ε) (hH : H.Finite) :
    ∀ᶠ j in atTop, ∀ y ∈ H, ‖coeff j (a y)‖ * r ^ j ≤ ε * ‖y‖ := by
  refine hH.eventually_all.mpr fun y _ => ?_
  by_cases hy : y = 0
  · simp [hy]
  exact ((ha.weight_tendsto y).eventually_lt tendsto_const_nhds
    (mul_pos hε (norm_pos_iff.mpr hy))).mono fun _ h => h.le

/-- Truncating the basis images at a common order preserves the finite tests,
and a slight enlargement of the radius reveals a witness to noncontraction. -/
theorem exists_cutoff [Algebra K Ω] [IsUltrametricDist Ω] [Fact p.Prime] [CharP K p]
    {r : ℝ} {a : K →+* PowerSeries Ω}
    (hx : IsPBasis p x) (hb : PMonomialBound p x A) (ha : IsPotentArc r a)
    (hH : H.Finite) (hM : 0 < M) (J : ℕ → ℕ) :
    ∃ d : ℕ, ∀ b : K →+* PowerSeries Ω,
      (∀ y, constantCoeff (b y) = algebraMap K Ω y) →
      (∀ i j, coeff j (b (x i)) = if j ≤ d then coeff j (a (x i)) else 0) →
      ∃ s : ℝ, 0 < s ∧ weights b s ∈ testRegion H M d (J d) ∩ violation := by
  have hA := hb.pos
  have hr := ha.radius_pos
  obtain ⟨ε, hε, hε'⟩ := exists_between (show 0 < min (min (1 / A ^ 2) (1 / A)) (min M (M / A)) by
    positivity)
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_div_iff₀' (sq_pos_of_pos hA),
    lt_div_iff₀' hA, lt_div_iff₀' hA] at hε'
  obtain ⟨d, hd⟩ := eventually_atTop.mp (eventually_weight_le ha hε (hH.union (Set.finite_range x)))
  refine ⟨d, fun b hbase hcoeff => ?_⟩
  -- Truncation is a small perturbation.
  have close : ∀ y j, ‖coeff j (b y) - coeff j (a y)‖ * r ^ j ≤ A * ε * ‖y‖ := by
    simp only [← map_sub]
    refine hx.norm_coeff_sub_le hb hr.le hε.le hε'.1.1.le ha.weight_le ?_ ?_
    · intro y
      rw [map_sub, hbase, ha.constantCoeff_eq, sub_self, norm_zero]
      positivity
    · intro i j
      rw [map_sub, hcoeff]
      split
      · rw [sub_self, norm_zero, zero_mul]
        positivity
      · rename_i hj
        rw [zero_sub, norm_neg]
        exact hd j (not_le.mp hj).le _ (.inr ⟨i, rfl⟩)
  -- Preserve finite tests, even through a small increase in radius.
  have hw : weights b r ∈ testRegion H M d (J d) := by
    intro y hy j _ hy₀ hj
    have hy₁ := norm_pos_iff.mpr hy₀
    have hl := weights_le hr (close y j)
    constructor
    · refine hl.trans_lt (max_lt (mul_lt_of_lt_one_left hy₁ hε'.1.2) ?_)
      exact Tate.coeff_lt_of_field hr a ha.weight_le ha.weight_tendsto hy₀ hj.ne'
    · intro hj'
      exact hl.trans_lt (max_lt (mul_lt_mul_of_pos_right hε'.2.2 hy₁)
        ((hd j hj'.le y (.inl hy)).trans_lt (mul_lt_mul_of_pos_right hε'.2.1 hy₁)))
  have hc : Continuous (weights b) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_const.mul (continuous_id'.pow _)
  have he : ∀ᶠ s in 𝓝[>] r, weights b s ∈ testRegion H M d (J d) :=
    nhdsWithin_le_nhds (((isOpen_testRegion hH).preimage hc).mem_nhds hw)
  obtain ⟨s, hs, hs'⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨s, hr.trans hs', hs, violation_of_close ha hε'.1.2 close hs'⟩

/-! ### Specialization -/

open MvPolynomial (aeval)

section

variable [Algebra K Ω] {σ : Type} (η : K →+* PowerSeries (MvPolynomial σ K)) (z : σ → Ω)

noncomputable def evalArc : K →+* PowerSeries Ω :=
  (PowerSeries.map (aeval z).toRingHom).comp η

theorem coeff_evalArc (y : K) (j : ℕ) :
    coeff j (evalArc η z y) = aeval z (coeff j (η y)) := by
  rw [evalArc, RingHom.comp_apply, coeff_map]
  rfl

theorem constantCoeff_evalArc (hη : ∀ y, constantCoeff (η y) = MvPolynomial.C y) (y : K) :
    constantCoeff (evalArc η z y) = algebraMap K Ω y := by
  rw [← coeff_zero_eq_constantCoeff, coeff_evalArc, coeff_zero_eq_constantCoeff, hη,
    MvPolynomial.aeval_C]

theorem exists_specialization [Finite σ] (h : SpecializesPolynomialNorms K Ω)
    {U : Set (K → ℕ → ℝ)} (hU : IsOpen U)
    {s : ℝ} (hz : weights (evalArc η z) s ∈ U) :
    ∃ w : σ → K, weights (evalArc η w) s ∈ U := by
  let f (g : MvPolynomial σ K → ℝ) (y : K) (j : ℕ) := g (coeff j (η y)) * s ^ j
  have hf : Continuous f :=
    continuous_pi fun _ => continuous_pi fun _ => (continuous_apply _).mul continuous_const
  unfold weights at hz ⊢
  simp only [coeff_evalArc] at hz ⊢
  obtain ⟨_, hw, w, rfl⟩ := mem_closure_iff.mp (h σ z) _ (hU.preimage hf) hz
  exact ⟨w, hw⟩

end

variable [Fact p.Prime] [CharP K p]

/-- A potent arc over a specializing extension yields a motion over the
ground field passing any prescribed finite tests. -/
public theorem hasMotionForFiniteTests_of_hasPotentExtension [IsUltrametricDist K]
    (hx : IsPBasis p x) (hb : PMonomialBound p x A) (hp : HasPotentExtension K) :
    HasMotionForFiniteTests (logNorm K) x := by
  intro H hH N J
  obtain ⟨Ω, _, _, _, hsim, r, a, ha⟩ := hp
  obtain ⟨d, hd⟩ := exists_cutoff hx hb ha hH (Real.exp_pos (-N)) J
  -- Universal arc with p-basis images of degree at most d.
  let σ := Fin n × Fin d
  let ψ (i : Fin n) : PowerSeries (MvPolynomial σ K) := PowerSeries.mk fun
    | 0 => MvPolynomial.C (x i)
    | j + 1 => if h : j < d then MvPolynomial.X (i, ⟨j, h⟩) else 0
  have hψ (i) : constantCoeff (ψ i) = MvPolynomial.C (x i) := by
    simp only [← coeff_zero_eq_constantCoeff, ψ, coeff_mk]
  obtain ⟨η, hη, hηx⟩ := (hx.existsUnique_powerSeriesLift _ ψ hψ).exists
  -- One specialization is the desired truncation of a.
  let z (ij : σ) := coeff (ij.2.val + 1) (a (x ij.1))
  have hz (i j) : coeff j (evalArc η z (x i)) = if j ≤ d then coeff j (a (x i)) else 0 := by
    cases j with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, constantCoeff_evalArc _ _ hη, ite_eq_left (Nat.zero_le d),
        ha.constantCoeff_eq]
    | succ j =>
      rw [coeff_evalArc, hηx]
      simp only [ψ, coeff_mk, Nat.succ_le_iff]
      by_cases h : j < d
      · rw [dite_eq_left h, MvPolynomial.aeval_X, ite_eq_left h]
      · rw [dite_eq_right h, map_zero, ite_eq_right h]
  obtain ⟨s, hs, hsu⟩ := hd _ (constantCoeff_evalArc _ _ hη) hz
  -- The finite tests transfer to a specialization over K.
  obtain ⟨w, hw⟩ :=
    exists_specialization _ _ hsim ((isOpen_testRegion hH).inter isOpen_violation) hsu
  have eqn (y : K) (j : ℕ) :
      expBot (logNorm K (coeff j (evalArc η w y)) + ↑(j • Real.log s)) =
        weights (evalArc η w) s y j := by
    rw [expBot_add, expBot_logNorm, expBot_coe, nsmul_eq_mul, Real.exp_nat_mul, Real.exp_log hs]
    rfl
  refine ⟨evalArc η w, Real.log s, d, constantCoeff_evalArc _ _ hη, ?_, ?_, ?_⟩
  · rintro i (_ | j) hj
    · exact (Nat.not_lt_zero d hj).elim
    rw [coeff_evalArc, hηx]
    simp only [ψ, coeff_mk, dite_eq_right (not_lt.mpr (Nat.lt_succ_iff.mp hj)), map_zero]
  · obtain ⟨y, j, h⟩ := hw.2
    exact ⟨y, j, by rwa [logNorm_lt, eqn]⟩
  · intro y hy j hj
    by_cases hy₀ : y = 0
    · simp [hy₀]
    by_cases hj₀ : j = 0
    · simp [hj₀, constantCoeff_evalArc _ _ hη]
    obtain ⟨h, h'⟩ := hw.1 y hy j hj hy₀ (Nat.pos_of_ne_zero hj₀)
    rw [le_logNorm, eqn]
    refine ⟨h.le, fun hj' => ?_⟩
    rw [le_logNorm, expBot_add, eqn, expBot_coe]
    rw [← le_div_iff₀ (Real.exp_pos N), div_eq_mul_inv, mul_comm ‖y‖, ← Real.exp_neg]
    exact (h' hj').le

end OAI.AlgebraicGeometry.Resolution.Approximation.Specialization
