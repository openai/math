module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevFourierModes
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Linear properties of closed Sobolev balls

Triangle inequality, products with sup norm, comparison with standard
`L²` at order zero, and closedness for various notions of convergence.

We also treat the Fourier truncation `truncate N` with sharp cutoff
`weight n ≤ N²`, its basic estimates (`HBall.trunc`,
`HBall.truncate_higher`, `HBall.truncate_error`) and convergence in
the Sobolev topology (`HBall.eventually_truncate`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section
open MeasureTheory

local notation "X" => Fin 3 → ℝ
open Filter
open scoped Topology ContDiff ComplexConjugate

namespace HBall

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ} {f g : X → E} {r s : ℝ}

/-! ## Scalar case -/

/-- Scalar version of the bound. -/
theorem scalar {f : X → ℝ} (h : HBall m f r) (S : Finset Freq) :
    ∑ n ∈ S, weight n ^ m * ‖coeff f n‖ ^ 2 ≤ r ^ 2 := by
  simpa using h.bound (ContinuousLinearMap.id ℝ ℝ) S

theorem of_scalar {f : X → ℝ}
    (hp : IsPeriodic f) (hc : Continuous f) (hr : 0 ≤ r)
    (h : ∀ S : Finset Freq, ∑ n ∈ S, weight n ^ m * ‖coeff f n‖ ^ 2 ≤ r ^ 2) :
    HBall m f r := by
  refine ⟨hp, hc, hr, fun L S => ?_⟩
  have e : (fun x => L (f x)) = fun x => L 1 * f x := by
    funext x
    simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul (f x) 1
  rw [e, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h S) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [coeff_mul, norm_mul, Complex.norm_real, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (L.unit_le_opNorm 1 norm_one.le) _)
    (mul_nonneg (pow_nonneg (weight_pos n).le _) (sq_nonneg _))

theorem norm_coeff_le {f : X → ℝ} (h : HBall m f r) (n : Freq) :
    ‖coeff f n‖ ≤ r := by
  apply le_of_sq_le_sq _ h.nonneg
  simpa only [Finset.sum_singleton, pow_zero, one_mul]
    using (h.lower (Nat.zero_le _)).scalar {n}

theorem eq_zero (h : HBall m f 0) : f = 0 := by
  change f = fun _ => 0
  refine eq_of_coeff_eq_clm h.periodic h.continuous (isPeriodic_const _) continuous_const
    fun L n => ?_
  simp only [map_zero, coeff_zero]
  have h0 := (h.clm L).norm_coeff_le n
  rwa [mul_zero, norm_le_zero_iff] at h0

/-! ## Elementary operations -/

theorem const (m : ℕ) (v : E) : HBall m (fun _ => v) ‖v‖ := by
  refine ⟨isPeriodic_const _, continuous_const, norm_nonneg _, fun L S => ?_⟩
  simp only [coeff_const, apply_ite (‖·‖), norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_ite, mul_zero, Finset.sum_ite_eq', weight_zero,
    one_pow, one_mul, Complex.norm_real]
  split
  · exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _
  · exact sq_nonneg _

theorem zero : HBall m (fun _ : X => (0 : E)) 0 := by
  simpa only [norm_zero] using const m (0 : E)

theorem translate (h : HBall m f r) (v : X) :
    HBall m (fun x => f (x + v)) r := by
  refine ⟨h.periodic.translate v, h.continuous.comp (continuous_id.add_const v),
    h.nonneg, fun L S => ?_⟩
  simp only [coeff_translate (h.periodic.comp L), norm_mul, norm_mode, one_mul]
  exact h.bound L S

theorem clm_of_le (h : HBall m f r) (L : E →L[ℝ] F) (hs : ‖L‖ ≤ s) :
    HBall m (fun x => L (f x)) (s * r) :=
  (h.clm L).mono (mul_le_mul_of_nonneg_right hs h.nonneg)

theorem clm_of_le_one (h : HBall m f r) (L : E →L[ℝ] F) (hs : ‖L‖ ≤ 1) :
    HBall m (fun x => L (f x)) r := by
  simpa only [one_mul] using h.clm_of_le L hs

theorem smul (h : HBall m f r) (a : ℝ) :
    HBall m (fun x => a • f x) (|a| * r) := by
  refine h.clm_of_le (a • ContinuousLinearMap.id ℝ E) ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

theorem neg (h : HBall m f r) : HBall m (fun x => -f x) r := by
  simpa only [neg_smul, one_smul, abs_neg, abs_one, one_mul] using h.smul (-1)

theorem smul_const {a : X → ℝ} (h : HBall m a r) (v : E) :
    HBall m (fun x => a x • v) (r * ‖v‖) := by
  rw [mul_comm]
  exact h.clm_of_le (ContinuousLinearMap.toSpanSingleton ℝ v)
    (ContinuousLinearMap.norm_toSpanSingleton v).le

/-! ## Triangle inequality -/

/-- Weighted coefficients on a finite set as a vector with Euclidean norm. -/
private def vec (m : ℕ) (f : X → ℝ) (S : Finset Freq) : PiLp 2 (fun _ : S => ℂ) :=
  WithLp.toLp 2 fun n => √(weight n ^ m) • coeff f n

private theorem vec_sq (m : ℕ) (f : X → ℝ) (S : Finset Freq) :
    ‖vec m f S‖ ^ 2 = ∑ n ∈ S, weight n ^ m * ‖coeff f n‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun n _ => ?_
  change ‖√(weight n ^ m) • coeff f n‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (pow_nonneg (weight_pos n).le _)]

private theorem vec_le {f : X → ℝ} (h : HBall m f r) (S : Finset Freq) :
    ‖vec m f S‖ ≤ r :=
  le_of_sq_le_sq ((vec_sq m f S).le.trans (h.scalar S)) h.nonneg

theorem add (h : HBall m f r) (k : HBall m g s) :
    HBall m (fun x => f x + g x) (r + s) := by
  refine ⟨h.periodic.add k.periodic, h.continuous.add k.continuous,
    add_nonneg h.nonneg k.nonneg, fun L S => ?_⟩
  have e : vec m (fun x => L (f x + g x)) S =
      vec m (fun x => L (f x)) S + vec m (fun x => L (g x)) S := by
    ext1 n
    simp only [map_add, vec, PiLp.add_apply, WithLp.ofLp_toLp]
    rw [coeff_add (h.clm L).continuous (k.clm L).continuous, smul_add]
  rw [← vec_sq, e, mul_add]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le _ _).trans (add_le_add (vec_le (h.clm L) S) (vec_le (k.clm L) S))) _

theorem sub (h : HBall m f r) (k : HBall m g s) :
    HBall m (fun x => f x - g x) (r + s) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {ι : Type*} {f : ι → X → E} {r : ι → ℝ}
    {S : Finset ι} (h : ∀ i ∈ S, HBall m (f i) (r i)) :
    HBall m (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ## Products

Because of scalarization by real linear functionals, we get the sup norm
on products of Sobolev spaces. The dual norm of a functional on a finite
product is the sum of the dual norms of its coordinate restrictions; we
use approximate maximizers in each coordinate.
-/

private theorem eval_le (L : E →L[ℝ] ℝ) {x : E} (hx : ‖x‖ ≤ 1) : L x ≤ ‖L‖ :=
  (le_abs_self _).trans (L.unit_le_opNorm x hx)

private theorem approx_dual (L : E →L[ℝ] ℝ) :
    ∃ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) ∧ Tendsto (fun n => L (x n)) atTop (𝓝 ‖L‖) := by
  obtain ⟨u, -, hu, ht⟩ := exists_seq_strictMono_tendsto ‖L‖
  have he (n) : ∃ x, ‖x‖ ≤ 1 ∧ u n ≤ L x := by
    obtain ⟨x, hx, h⟩ := L.exists_lt_apply_of_lt_opNorm (hu n)
    rcases lt_abs.mp h with h | h
    · exact ⟨x, hx.le, h.le⟩
    · exact ⟨-x, (norm_neg x).le.trans hx.le, (map_neg L x).symm ▸ h.le⟩
  choose x hx hb using he
  exact ⟨x, hx, tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hb
    (fun n => eval_le L (hx n))⟩

theorem prodMk_same (h : HBall m f r) {g : X → F} (k : HBall m g r) :
    HBall m (fun x => (f x, g x)) r := by
  refine ⟨h.periodic.prodMk k.periodic, h.continuous.prodMk k.continuous,
    h.nonneg, fun L S => ?_⟩
  let A := L.comp (ContinuousLinearMap.inl ℝ E F)
  let B := L.comp (ContinuousLinearMap.inr ℝ E F)
  have e (x y) : A x + B y = L (x, y) := by
    change L (x, 0) + L (0, y) = _
    rw [← map_add]
    simp
  have hb : ‖A‖ + ‖B‖ ≤ ‖L‖ := by
    obtain ⟨x, hx, hx'⟩ := approx_dual A
    obtain ⟨y, hy, hy'⟩ := approx_dual B
    refine le_of_tendsto' (hx'.add hy') fun n => ?_
    rw [e]
    exact eval_le L (max_le (hx n) (hy n))
  have hadd := (h.clm A).add (k.clm B)
  simp only [e, ← add_mul] at hadd
  exact (hadd.mono (mul_le_mul_of_nonneg_right hb h.nonneg)).scalar S

theorem prodMk (h : HBall m f r) {g : X → F} (k : HBall m g s) :
    HBall m (fun x => (f x, g x)) (max r s) :=
  (h.mono (le_max_left r s)).prodMk_same (k.mono (le_max_right r s))

theorem fst {f : X → E × F} (h : HBall m f r) :
    HBall m (fun x => (f x).1) r := by
  apply h.clm_of_le_one (ContinuousLinearMap.fst ℝ E F)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => ?_
  rw [one_mul]
  exact le_max_left _ _

theorem snd {f : X → E × F} (h : HBall m f r) :
    HBall m (fun x => (f x).2) r := by
  apply h.clm_of_le_one (ContinuousLinearMap.snd ℝ E F)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => ?_
  rw [one_mul]
  exact le_max_right _ _

section Pi

variable {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  {gpi : X → ∀ i, G i}

theorem apply (h : HBall m gpi r) (i : ι) :
    HBall m (fun x => gpi x i) r := by
  apply h.clm_of_le_one (ContinuousLinearMap.proj i)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact norm_le_pi_norm x i

theorem pi' (hr : 0 ≤ r) (h : ∀ i, HBall m (fun x => gpi x i) r) :
    HBall m gpi r := by
  classical
  refine ⟨fun x n => funext fun i => (h i).periodic x n,
    continuous_pi fun i => (h i).continuous, hr, fun L S => ?_⟩
  let A (i) := L.comp (ContinuousLinearMap.single ℝ G i)
  have e (x : ∀ i, G i) : ∑ i, A i (x i) = L x := by
    change ∑ i, L (Pi.single i (x i)) = _
    rw [← map_sum, Finset.univ_sum_single]
  have hb : ∑ i, ‖A i‖ ≤ ‖L‖ := by
    choose x hx ht using fun i => approx_dual (A i)
    refine le_of_tendsto' (tendsto_finsetSum _ fun i _ => ht i) fun n => ?_
    rw [e (fun i => x i n)]
    exact eval_le L ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => hx i n)
  have hsum := sum (S := Finset.univ) fun i _ => (h i).clm (A i)
  simp only [e, ← Finset.sum_mul] at hsum
  exact (hsum.mono (mul_le_mul_of_nonneg_right hb hr)).scalar S

theorem pi [Nonempty ι] (h : ∀ i, HBall m (fun x => gpi x i) r) :
    HBall m gpi r :=
  pi' (h (Classical.ofNonempty)).nonneg h

end Pi

/-! ## Comparison with L² -/

theorem integral_sq_le {f : X → ℝ} (h : HBall 0 f r) :
    ∫ x, (f x) ^ 2 ∂vol ≤ r ^ 2 := by
  refine le_of_tendsto' (hasSum_coeff_sq h.periodic h.continuous) fun S => ?_
  simpa only [pow_zero, one_mul] using h.scalar S

private theorem exists_norm_le_sum_sq [FiniteDimensional ℝ E] :
    ∃ L : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ), ∀ x, ‖x‖ ^ 2 ≤ ∑ i, L i x ^ 2 := by
  obtain ⟨e⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp)
  let D := ‖e.symm.toContinuousLinearMap‖
  refine ⟨fun i => D • (PiLp.proj 2 _ i).comp e.toContinuousLinearMap, fun x => ?_⟩
  have hx : ‖x‖ ≤ D * ‖e x‖ :=
    (congrArg norm (e.symm_apply_apply x)).symm.le.trans
      (e.symm.toContinuousLinearMap.le_opNorm (e x))
  refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change _ ≤ (D * e x i) ^ 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow]

theorem exists_bound_integral_norm_sq [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : X → E⦄ ⦃r : ℝ⦄, HBall 0 f r →
      ∫ x, ‖f x‖ ^ 2 ∂vol ≤ (C * r) ^ 2 := by
  obtain ⟨L, hL⟩ := exists_norm_le_sum_sq (E := E)
  have hpos : 0 < 1 + ∑ i, ‖L i‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨_, Real.sqrt_pos.mpr hpos, fun f r h => ?_⟩
  have hi (i) : Integrable (fun x => L i (f x) ^ 2) vol :=
    integrable_vol ((h.clm (L i)).continuous.pow 2)
  calc
    _ ≤ ∫ x, ∑ i, L i (f x) ^ 2 ∂vol := integral_mono
          (integrable_vol (h.continuous.norm.pow 2))
          (integrable_finsetSum _ fun i _ => hi i) fun x => hL (f x)
    _ ≤ ∑ i, (‖L i‖ * r) ^ 2 := by
      rw [integral_finsetSum _ fun i _ => hi i]
      exact Finset.sum_le_sum fun i _ => (h.clm (L i)).integral_sq_le
    _ ≤ _ := by
      simp only [mul_pow, Real.sq_sqrt hpos.le, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

theorem of_integral_norm_sq_le
    (hp : IsPeriodic f) (hc : Continuous f) (hr : 0 ≤ r)
    (h : ∫ x, ‖f x‖ ^ 2 ∂vol ≤ r ^ 2) : HBall 0 f r := by
  refine ⟨hp, hc, hr, fun L S => ?_⟩
  have hc' : Continuous (fun x => L (f x)) := L.continuous.comp hc
  have hs := hasSum_coeff_sq (hp.comp L) hc'
  simp only [pow_zero, one_mul]
  calc
    _ ≤ ∫ x, L (f x) ^ 2 ∂vol :=
          (hs.summable.sum_le_tsum S fun _ _ => sq_nonneg _).trans_eq hs.tsum_eq
    _ ≤ ∫ x, ‖L‖ ^ 2 * ‖f x‖ ^ 2 ∂vol := by
      refine integral_mono (integrable_vol (hc'.pow 2))
        ((integrable_vol (hc.norm.pow 2)).const_mul _) fun x => ?_
      dsimp only
      rw [← mul_pow, ← sq_abs (L (f x))]
      exact pow_le_pow_left₀ (abs_nonneg _) (L.le_opNorm _) _
    _ ≤ _ := by
      rw [integral_const_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem of_norm_le
    (hp : IsPeriodic f) (hc : Continuous f) (h : ∀ x, ‖f x‖ ≤ r) :
    HBall 0 f r := by
  apply of_integral_norm_sq_le hp hc ((norm_nonneg _).trans (h 0))
  calc
    _ ≤ ∫ _x, r ^ 2 ∂vol := integral_mono
          (integrable_vol (hc.norm.pow 2)) (integrable_const _)
          fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) _
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-! ## Limits -/

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → X → E} {b : ι → ℝ}

theorem of_tendsto_coeff
    (hu : ∀ᶠ i in l, HBall m (u i) (b i))
    (hp : IsPeriodic f) (hc : Continuous f)
    (h : ∀ L : E →L[ℝ] ℝ, ∀ n, Tendsto (fun i => coeff (L ∘ u i) n) l
      (𝓝 (coeff (L ∘ f) n)))
    (hb : Tendsto b l (𝓝 r)) : HBall m f r := by
  refine ⟨hp, hc, ge_of_tendsto hb (hu.mono fun _ hi => hi.nonneg), fun L S => ?_⟩
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun n _ => tendsto_const_nhds.mul ((h L n).norm.pow 2))
    ((tendsto_const_nhds.mul hb).pow 2)
    (hu.mono fun _ hi => hi.bound L S)

theorem of_tendsto_H0
    (hu : ∀ᶠ i in l, HBall m (u i) (b i))
    (h : ∀ ε > 0, ∀ᶠ i in l, HBall 0 (fun x => u i x - f x) ε)
    (hb : Tendsto b l (𝓝 r)) : HBall m f r := by
  have hf : ∃ s, HBall 0 f s := by
    obtain ⟨i, hi, hi'⟩ := (hu.and (h 1 zero_lt_one)).exists
    refine ⟨b i + 1, ?_⟩
    simpa only [sub_sub_cancel] using (hi.lower (Nat.zero_le _)).sub hi'
  obtain ⟨s, hs⟩ := hf
  refine of_tendsto_coeff hu hs.periodic hs.continuous (fun L n => ?_) hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hL := lt_add_one ‖L‖
  have hpos := (norm_nonneg _).trans_lt hL
  have hδ := div_pos hε hpos
  filter_upwards [hu, h _ hδ] with i hi hi'
  simp only [dist_eq_norm, Function.comp_def,
    ← coeff_sub (hi.clm L).continuous (hs.clm L).continuous, ← map_sub]
  exact ((hi'.clm L).norm_coeff_le _).trans_lt
    ((mul_lt_mul_of_pos_right hL hδ).trans_eq (mul_div_cancel₀ _ hpos.ne'))

theorem of_tendstoUniformly
    (hu : ∀ᶠ i in l, HBall m (u i) (b i))
    (h : TendstoUniformly u f l)
    (hb : Tendsto b l (𝓝 r)) : HBall m f r := by
  have hc := h.continuous (hu.mono fun _ hi => hi.continuous).frequently
  have hp : IsPeriodic f := fun x n =>
    tendsto_nhds_unique_of_eventuallyEq (h.tendsto_at _) (h.tendsto_at _)
      (hu.mono fun _ hi => hi.periodic x n)
  refine of_tendsto_H0 hu (fun ε hε => ?_) hb
  filter_upwards [hu, Metric.tendstoUniformly_iff.mp h ε hε] with i hi hi'
  refine of_norm_le (hi.periodic.sub hp) (hi.continuous.sub hc) fun x => ?_
  rw [← dist_eq_norm, dist_comm]
  exact (hi' x).le

end Limits

theorem of_forall_gt (h : ∀ R > r, HBall m f R) : HBall m f r := by
  have h₀ := h _ (lt_add_one r)
  exact of_tendsto_coeff (u := fun _ => f) (l := 𝓝[>] r) (b := id)
    (eventually_mem_nhdsWithin.mono h) h₀.periodic h₀.continuous
    (fun _ _ => tendsto_const_nhds) nhdsWithin_le_nhds

end HBall

/-! ## Truncation -/

section Truncation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → E}

theorem modePart_eq {f : X → ℝ} (hf : Continuous f) (n : Freq) (x : X) :
    modePart n f x = (coeff f n * mode n x).re := by
  have h : Integrable (fun y => mode (-n) y * (f y : ℂ)) vol :=
    integrable_vol ((continuous_mode _).mul (Complex.continuous_ofReal.comp hf))
  have hr : (coeff f n).re = ∫ y, (mode (-n) y * (f y : ℂ)).re ∂vol :=
    (integral_re h).symm
  have hi : (coeff f n).im = ∫ y, (mode (-n) y * (f y : ℂ)).im ∂vol :=
    (integral_im h).symm
  rw [Complex.mul_re, hr, hi]
  simp only [modePart, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add, mode_neg, Complex.conj_re,
    Complex.conj_im, neg_mul, integral_neg, sub_neg_eq_add]
  rw [mul_comm, mul_comm (mode n x).im]

private theorem int_re (hf : Continuous f) (n : Freq) :
    Integrable (fun y => (mode n y).re • f y) vol :=
  integrable_vol ((Complex.continuous_re.comp (continuous_mode _)).smul hf)

private theorem int_im (hf : Continuous f) (n : Freq) :
    Integrable (fun y => (mode n y).im • f y) vol :=
  integrable_vol ((Complex.continuous_im.comp (continuous_mode _)).smul hf)

theorem modePart_clm [CompleteSpace E] [CompleteSpace F]
    (hf : Continuous f) (L : E →L[ℝ] F) (n : Freq) (x : X) :
    modePart n (fun y => L (f y)) x = L (modePart n f x) := by
  rw [modePart, modePart, map_add, map_smul, map_smul,
    ← L.integral_comp_comm (int_re hf _), ← L.integral_comp_comm (int_im hf _)]
  simp only [map_smul]

theorem truncate_clm [CompleteSpace E] [CompleteSpace F]
    (hf : Continuous f) (L : E →L[ℝ] F) (N : ℕ) (x : X) :
    truncate N (fun y => L (f y)) x = L (truncate N f x) := by
  simp only [truncate, modePart_clm hf, map_sum]

theorem truncate_add (hf : Continuous f) {g : X → E} (hg : Continuous g)
    (N : ℕ) (x : X) :
    truncate N (fun y => f y + g y) x = truncate N f x + truncate N g x := by
  rw [truncate, truncate, truncate, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [modePart, smul_add, integral_add (int_re hf _) (int_re hg _),
    integral_add (int_im hf _) (int_im hg _)]
  rw [add_add_add_comm]

theorem truncate_smul (f : X → E) (a : ℝ) (N : ℕ) (x : X) :
    truncate N (fun y => a • f y) x = a • truncate N f x := by
  rw [truncate, truncate, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [modePart, smul_add, smul_comm _ a, integral_smul]

theorem isPeriodic_modePart (n : Freq) (f : X → E) :
    IsPeriodic (modePart n f) := by
  intro x k
  rw [modePart, modePart, isPeriodic_mode n x k]

theorem contDiff_modePart (n : Freq) (f : X → E) :
    ContDiff ℝ ∞ (modePart n f) := by
  exact ((Complex.reCLM.contDiff.comp (contDiff_mode n)).smul contDiff_const).add
    ((Complex.imCLM.contDiff.comp (contDiff_mode n)).smul contDiff_const)

theorem isPeriodic_truncate (N : ℕ) (f : X → E) :
    IsPeriodic (truncate N f) := by
  intro x k
  simp only [truncate, isPeriodic_modePart _ f x k]

theorem contDiff_truncate (N : ℕ) (f : X → E) :
    ContDiff ℝ ∞ (truncate N f) := by
  exact ContDiff.sum fun n _ => contDiff_modePart n f

theorem continuous_truncate (N : ℕ) (f : X → E) :
    Continuous (truncate N f) :=
  (contDiff_truncate N f).continuous

/-! ## Truncations as Fourier multipliers -/

theorem truncate_eq {f : X → ℝ} (hf : Continuous f) (N : ℕ) (x : X) :
    Complex.ofReal (truncate N f x) = ∑ n ∈ band N, coeff f n * mode n x := by
  simp only [truncate, modePart_eq hf, ← Complex.re_sum]
  apply Complex.conj_eq_iff_re.mp
  rw [map_sum]
  refine Finset.sum_equiv (Equiv.neg Freq) (fun _ => neg_mem_band.symm) fun k _ => ?_
  rw [map_mul, ← mode_neg, ← coeff_neg_freq]
  rfl

theorem coeff_truncate {f : X → ℝ} (hf : Continuous f) (N : ℕ) (n : Freq) :
    coeff (truncate N f) n = if n ∈ band N then coeff f n else 0 := by
  rw [coeff]
  simp_rw [truncate_eq hf, Finset.mul_sum, mul_left_comm _ (coeff f _), ← mode_add]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_mode, neg_add_eq_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq]
  · exact fun k _ => integrable_vol ((continuous_mode _).const_mul _)

theorem coeff_clm_truncate [CompleteSpace E]
    (hf : Continuous f) (L : E →L[ℝ] ℝ) (N : ℕ) (n : Freq) :
    coeff (fun x => L (truncate N f x)) n =
      if n ∈ band N then coeff (fun x => L (f x)) n else 0 := by
  simp only [← truncate_clm hf]
  exact coeff_truncate (L.continuous.comp hf) N n

theorem truncate_truncate [CompleteSpace E] (hf : Continuous f) (M N : ℕ) :
    truncate M (truncate N f) = truncate (min M N) f := by
  refine eq_of_coeff_eq_clm (isPeriodic_truncate _ _) (continuous_truncate _ _)
    (isPeriodic_truncate _ _) (continuous_truncate _ _) fun L n => ?_
  have h : n ∈ band (min M N) ↔ n ∈ band M ∧ n ∈ band N := by
    refine ⟨fun hn => ⟨band_mono (min_le_left _ _) hn, band_mono (min_le_right _ _) hn⟩,
      fun hn => ?_⟩
    rcases min_choice M N with he | he
    · exact he.symm ▸ hn.1
    · exact he.symm ▸ hn.2
  simp only [coeff_clm_truncate (continuous_truncate _ _), coeff_clm_truncate hf,
    h, ite_and]

private theorem coeff_clm_fderiv (hp : IsPeriodic f) (hc : ContDiff ℝ 1 f)
    (L : E →L[ℝ] ℝ) (i : Fin 3) (n : Freq) :
    coeff (fun x => L (fderiv ℝ f x (Pi.single i 1))) n =
      (Complex.I * freqVal n i) * coeff (fun x => L (f x)) n := by
  rw [← coeff_fderiv (hp.comp L) (L.contDiff.comp hc)]
  have hd (x) : HasFDerivAt (fun x => L (f x)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x (hc.differentiable one_ne_zero x).hasFDerivAt
  simp only [(hd _).fderiv, ContinuousLinearMap.comp_apply]

theorem truncate_fderiv [CompleteSpace E] (hp : IsPeriodic f) (hc : ContDiff ℝ 1 f)
    (N : ℕ) (i : Fin 3) (x : X) :
    truncate N (fun y => fderiv ℝ f y (Pi.single i 1)) x =
      fderiv ℝ (truncate N f) x (Pi.single i 1) := by
  have ht := isPeriodic_truncate N f
  have ht' : ContDiff ℝ 1 (truncate N f) := (contDiff_truncate N f).of_le (by simp)
  suffices truncate N (fun y => fderiv ℝ f y (Pi.single i 1)) =
      fun x => fderiv ℝ (truncate N f) x (Pi.single i 1) from congrFun this x
  refine eq_of_coeff_eq_clm (isPeriodic_truncate _ _) (continuous_truncate _ _)
    (ht.fderiv.comp (fun T => T (Pi.single i 1)))
    ((ht'.continuous_fderiv one_ne_zero).clm_apply continuous_const) fun L n => ?_
  rw [coeff_clm_truncate ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const),
    coeff_clm_fderiv hp hc, coeff_clm_fderiv ht ht', coeff_clm_truncate hc.continuous,
    mul_ite, mul_zero]

end Truncation

/-! ## Truncation estimates -/

section TruncationBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {f : X → E} {r : ℝ}

theorem HBall.truncate_higher [CompleteSpace E]
    (h : HBall m f r) (N k : ℕ) :
    HBall (m + k) (truncate N f) ((N : ℝ) ^ k * r) := by
  have hN : 0 ≤ (N : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg _) _
  refine ⟨isPeriodic_truncate _ _, continuous_truncate _ _, mul_nonneg hN h.nonneg,
    fun L S => ?_⟩
  rw [mul_left_comm, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.bound L S) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [coeff_clm_truncate h.continuous, pow_add, mul_comm (weight n ^ m),
    mul_assoc, pow_right_comm (N : ℝ)]
  have hw := (weight_pos n).le
  split
  next hn =>
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw (mem_band.mp hn) _)
      (mul_nonneg (pow_nonneg hw _) (sq_nonneg _))
  next =>
    rw [norm_zero, sq, zero_mul, mul_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _)
      (mul_nonneg (pow_nonneg hw _) (sq_nonneg _))

theorem HBall.trunc [CompleteSpace E] (h : HBall m f r) (N : ℕ) :
    HBall m (truncate N f) r := by
  simpa only [add_zero, pow_zero, one_mul] using h.truncate_higher N 0

private theorem sum_error {f : X → ℝ} (hf : Continuous f) (S : Finset Freq) (N m : ℕ) :
    ∑ n ∈ S, weight n ^ m * ‖coeff (fun x => truncate N f x - f x) n‖ ^ 2 =
      ∑ n ∈ S \ band N, weight n ^ m * ‖coeff f n‖ ^ 2 := by
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_sub (continuous_truncate _ _) hf, coeff_truncate hf, ite_not]
  split
  · rw [sub_self, norm_zero, sq, zero_mul, mul_zero]
  · rw [zero_sub, norm_neg]

theorem HBall.truncate_error [CompleteSpace E] (h : HBall (m + 1) f r)
    {N : ℕ} (hN : 0 < N) :
    HBall m (fun x => truncate N f x - f x) (r / N) := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨(isPeriodic_truncate _ _).sub h.periodic,
    (continuous_truncate _ _).sub h.continuous, div_nonneg h.nonneg hN'.le, fun L S => ?_⟩
  simp only [map_sub, ← truncate_clm h.continuous]
  rw [sum_error (h.clm L).continuous, ← mul_div_assoc, div_pow,
    le_div_iff₀' (sq_pos_of_pos hN'), Finset.mul_sum]
  refine le_trans ?_ (h.bound L (S \ band N))
  refine Finset.sum_le_sum fun n hn => ?_
  have hlt : (N : ℝ) ^ 2 < weight n :=
    lt_of_not_ge (mt mem_band.mpr (Finset.mem_sdiff.mp hn).2)
  rw [pow_succ' (weight n) m, mul_assoc]
  exact mul_le_mul_of_nonneg_right hlt.le
    (mul_nonneg (pow_nonneg (weight_pos _).le _) (sq_nonneg _))

private theorem eventually_truncate_real {f : X → ℝ} (h : HBall m f r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, HBall m (fun x => truncate N f x - f x) ε := by
  have hs : Summable (fun n => weight n ^ m * ‖coeff f n‖ ^ 2) :=
    summable_of_sum_le
      (fun n => mul_nonneg (pow_nonneg (weight_pos n).le _) (sq_nonneg _)) h.scalar
  obtain ⟨T, hT⟩ := summable_iff_vanishing_norm.mp hs _ (sq_pos_of_pos hε)
  filter_upwards [tendsto_band.eventually (eventually_ge_atTop T)] with N hN
  refine HBall.of_scalar ((isPeriodic_truncate _ _).sub h.periodic)
    ((continuous_truncate _ _).sub h.continuous) hε.le fun S => ?_
  rw [sum_error h.continuous]
  refine (le_abs_self _).trans (hT _ ?_).le
  exact Finset.disjoint_left.mpr fun _ hn hn' => (Finset.mem_sdiff.mp hn).2 (hN hn')

private theorem eventually_of_dual [FiniteDimensional ℝ E] {u : ℕ → X → E}
    (h : ∀ (L : E →L[ℝ] ℝ) (δ : ℝ), 0 < δ → ∀ᶠ N in atTop, HBall m (fun x => L (u N x)) δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, HBall m (u N) ε := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let D := ‖e.symm.toContinuousLinearMap‖ + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hδ := div_pos hε hD
  have hpi : ∀ᶠ N in atTop, ∀ i, HBall m (fun x => e (u N x) i) (ε / D) :=
    eventually_all.mpr fun i => h ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap) _ hδ
  filter_upwards [hpi] with N hN
  have hb : HBall m (fun x => e (u N x)) (ε / D) := HBall.pi' hδ.le hN
  have hback : HBall m (fun x => e.symm (e (u N x))) (D * (ε / D)) :=
    hb.clm_of_le e.symm.toContinuousLinearMap (lt_add_one _).le
  simpa only [e.symm_apply_apply, mul_div_cancel₀ _ hD.ne'] using hback

/-- Strong convergence of truncations (with no loss in order). -/
theorem HBall.eventually_truncate [FiniteDimensional ℝ E]
    (h : HBall m f r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, HBall m (fun x => truncate N f x - f x) ε := by
  let := FiniteDimensional.complete ℝ E
  refine eventually_of_dual (fun L δ hδ => ?_) hε
  simp only [map_sub, ← truncate_clm h.continuous]
  exact eventually_truncate_real (h.clm L) hδ

end TruncationBounds

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
