module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moment boosting; dyadic profiles and bounds

Here we prove the uniform estimates for the multipliers at a patch.

* `Booster.approx`: Taylor cancellation. A finite version of the reference
  A3.1 dilation series: normalize a polynomial with roots 2^i (1≤i≤k)
  and expand using binary choices in each of its k factors.
* `Patch.μ_eq`: actual multiplier is this explicit boost of Fourier transform of bump.
* `Patch.μ_jet`, `rate_μ`, `rate_sub_μ`: symbol, high and low frequency bounds.
* `Dyadic.Annular` rapid envelopes, including analysis and synthesis estimates.
* Telescoping identities for the band and partner multipliers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Micro
open scoped Ultra.Grow

open MeasureTheory Set Filter Topology Ultra
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed

variable {n k m : ℕ}

lemma dyad_succ (k : ℕ) : dyad (k+1) = dyad k * 2 := pow_succ ..

namespace Booster

/-! ## Finite expansion for the moment boost

At stage k the nodes d range from 1 to 2^k (with multiplicities). Apply
the weights to f(d*x/(8*2^k)) to approximate f(0) to increasing order.
-/

/-- Index for terms in the expansion. -/
def Node : ℕ → Type
  | 0 => Unit
  | k+1 => Node k ⊕ Node k

instance instNode : (k : ℕ) → Fintype (Node k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => by letI := instNode k; exact inferInstanceAs (Fintype (Node k ⊕ Node k))

def d : {k : ℕ} → Node k → ℝ
  | 0, _ => 1
  | _+1, .inl j => d j
  | _+1, .inr j => 2 * d j

def q (k : ℕ) := (dyad (k+1))⁻¹

def w : {k : ℕ} → Node k → ℝ
  | 0, _ => 1
  | k+1, .inl j => (1 - q k)⁻¹ * w j
  | k+1, .inr j => (1 - q k)⁻¹ * -q k * w j

private theorem qp (k) : 0 < q k := inv_pos.mpr (dyad_pos _)
private theorem qle (k) : q k ≤ 2⁻¹ :=
  (inv_le_inv₀ (dyad_pos _) (by norm_num)).mpr (by rw [dyad_succ]; linarith [one_le_dyad k])

private theorem rp (k) : 0 < 1 - q k := by linarith [qle k]

lemma d_range (j : Node k) : 1 ≤ d j ∧ d j ≤ dyad k := by
  induction k with
  | zero => simp [d, dyad_zero]
  | succ k ih =>
    rw [dyad_succ]
    cases j with
    | inl j => rw [d]; exact ⟨(ih j).1, by linarith [ih j]⟩
    | inr j => rw [d]; constructor <;> linarith [ih j]

section
variable {A : Type*} [AddCommMonoid A]

set_option backward.isDefEq.respectTransparency.types false in
lemma sum0 (f : Node 0 → A) : ∑ j, f j = f () := by
  change ∑ j : Unit, f j = _
  simp

lemma sumSucc (f : Node (k+1) → A) :
    ∑ j, f j = ∑ j, f (.inl j) + ∑ j, f (.inr j) :=
  Fintype.sum_sum_type _

end

lemma moment (hm : m ≤ k) :
    ∑ j : Node k, w j * d j ^ m = if m = 0 then 1 else 0 := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := by omega
    rw [sum0]; simp [w]
  | succ k ih =>
    have h : ∑ j : Node (k+1), w j * d j ^ m =
        ((1 - q k)⁻¹ * (1 - q k * 2^m)) * ∑ j : Node k, w j * d j ^ m := by
      rw [sumSucc, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w, w, d, d, mul_pow]
      ring
    rw [h]
    rcases eq_or_ne m 0 with rfl|h0
    · rw [ih (Nat.zero_le _)]
      simpa using inv_mul_cancel₀ (rp k).ne'
    rcases hm.eq_or_lt with rfl|h
    · rw [show q k * 2^(k+1) = 1 from inv_mul_cancel₀ (dyad_pos _).ne']
      simp
    · rw [ih (Nat.lt_succ_iff.mp h), ite_eq_right h0, mul_zero]

def cost (m : ℕ) : ℝ := Real.exp (2 * (1 + 2 ^ m))

lemma cost_pos (m) : 0 < cost m := Real.exp_pos _

lemma cost_le (k m : ℕ) : ∑ j : Node k, |w j| * d j ^ m ≤ cost m := by
  let C : ℝ := 2 * (1 + 2 ^ m)
  refine le_trans (b := Real.exp ((1 - (dyad k)⁻¹) * C)) ?_
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left (by unfold C; positivity)
      (sub_le_self _ (inv_nonneg.mpr (dyad_pos _).le))))
  induction k with
  | zero => rw [sum0]; simp [w, d, dyad_zero]
  | succ k ih =>
    have h : ∑ j : Node (k+1), |w j| * d j ^ m =
        ((1 - q k)⁻¹ * (1 + q k * 2^m)) * ∑ j : Node k, |w j| * d j ^ m := by
      rw [sumSucc, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w, w, d, d, mul_pow]
      simp only [abs_mul, abs_neg, abs_inv, abs_of_pos (rp k), abs_of_pos (qp k)]
      ring
    have ha : (1 - q k)⁻¹ * (1 + q k * 2^m) ≤ Real.exp (q k * C) := by
      apply le_trans _ (Real.add_one_le_exp _)
      rw [inv_mul_le_iff₀ (rp k)]
      have : 0 ≤ q k * (1 + 2^m) * (1 - q k * 2) :=
        mul_nonneg (mul_nonneg (qp k).le (by positivity)) (by linarith [qle k])
      unfold C
      linarith only [this]

    have hh : 1 - (dyad (k+1))⁻¹ = q k + (1 - (dyad k)⁻¹) := by
      rw [q, dyad_succ, mul_inv_rev]
      ring
    rw [h, hh, add_mul, Real.exp_add]
    exact mul_le_mul ha ih (Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (d_range j).1) _))
      (Real.exp_pos _).le

lemma sum_wt_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Node k → E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖f j‖ ≤ d j ^ m * C) :
    ‖∑ j, w j • f j‖ ≤ cost m * C := by
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (cost_le k m) hC))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

lemma sum_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Node k → E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖f j‖ ≤ C) :
    ‖∑ j, w j • f j‖ ≤ cost 0 * C :=
  sum_wt_le _ hC (fun j => by simpa using h j)

/-- Actual sampling distance multiplier. -/
def step (j : Node k) : ℝ := d j / (8 * dyad k)

lemma step_pos (j : Node k) : 0 < step j :=
  div_pos (one_pos.trans_le (d_range j).1) (mul_pos (by norm_num) (dyad_pos _))

lemma step_le (j : Node k) : step j ≤ 1/8 := by
  rw [step, div_le_iff₀ (mul_pos (by norm_num) (dyad_pos _))]
  linarith only [(d_range j).2]

open Taylor in
private lemma sum_cut {f : V n → ℂ} (x : V n) (hm : m ≤ k) :
    ∑ j : Node k, w j • cut m f (step j • x) = f 0 := by
  let y := (8 * dyad k)⁻¹ • x
  have he (j : Node k) : step j • x = d j • y := by rw [step, div_eq_mul_inv, mul_smul]
  simp only [he, cut_sum, isHom_piece.scale, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · rw [moment (Nat.zero_le _)]
    simp
  · intro i hi hne
    rw [moment ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm), ite_eq_right hne, zero_smul]

/-- Taylor approximation at zero along a smooth segment. -/
lemma approx {f : V n → ℂ} {x : V n} {C R : ℝ} (hR : ‖x‖ ≤ R) (hm : 0 < m) (hk : m ≤ k+1)
    (hf : ∀ t ∈ Icc 0 ((1:ℝ)/8), ContDiffAt ℝ m f (t • x) ∧
      ‖iteratedFDeriv ℝ m f (t • x)‖ ≤ C) :
    ‖(∑ j : Node k, w j • f (step j • x)) - f 0‖ ≤
      cost m * (C * (R / dyad k)^m) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf 0 ⟨le_rfl, by norm_num⟩).2
  have hR' := (norm_nonneg _).trans hR
  rw [← sum_cut (f := f) x (Nat.le_of_succ_le_succ hk), ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  refine sum_wt_le _ (mul_nonneg hC (pow_nonneg (div_nonneg hR' (dyad_pos _).le) _))
    (fun j => ?_)
  have ht {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : t * step j ∈ Icc (0:ℝ) (1/8) :=
    ⟨mul_nonneg ht.1 (step_pos j).le,
      (mul_le_of_le_one_left (step_pos j).le ht.2).trans (step_le _)⟩
  apply le_trans (Taylor.norm_sub_cut_le (C := C) (fun t h => by
    rw [smul_smul]; exact (hf _ (ht h)).1)
    (fun t h => by rw [smul_smul]; exact (hf _ (ht h)).2))
  refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans ?_
  rw [mul_left_comm (d j ^ _), ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) hC
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (step_pos j), step,
    mul_div_assoc', div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg (zero_le_one.trans (d_range j).1) hR')
    (mul_le_mul_of_nonneg_left hR (zero_le_one.trans (d_range j).1))
    (dyad_pos _) (by linarith [dyad_pos k])

end Booster

/-! ## Fixed seed Fourier decay -/

namespace Booster

lemma decay {f : V n → ℂ} (hc : ContDiff ℝ m f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖ft f ξ‖ * brk ξ ^ m ≤ C := by
  obtain ⟨B, hB⟩ := ((List.finite_length_le _ m).image (fun l => ∫ x, ‖pds l f x‖)).bddAbove
  let C : ℝ := (1 + Fintype.card (Fin n))^m * B
  refine ⟨max 1 C, one_pos.trans_le (le_max_left ..), fun ξ => le_max_of_le_right ?_⟩
  have hb (l : List (Fin n)) (hl : l.length ≤ m) :
      ∫ x, ‖pds l f x‖ ≤ B * 1⁻¹ ^ l.length := by
    rw [inv_one, one_pow, mul_one]; exact hB ⟨l, hl, rfl⟩
  simpa only [one_smul] using norm_ft_decay_of_integrable one_pos hc (integrable_pds hc hs) hb ξ

private lemma monCD (z : ℂ) (l : List (Fin n)) : ContDiff ℝ ∞ (freqMon z l) := by
  induction l with
  | nil => rw [funext (freqMon_nil (ι := Fin n) z)]; exact contDiff_const
  | cons i l ih =>
    rw [funext (freqMon_cons z i l)]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))).mul ih

lemma jetDecay {f : V n → ℂ} (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖iteratedFDeriv ℝ m (ft f) ξ‖ * brk ξ ^ r ≤ C := by
  have hi (l : List (Fin n)) : ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖pds l (ft f) ξ‖ * brk ξ ^ r ≤ C := by
    rw [pds_ft hc.continuous hs]
    exact decay (((monCD _ _).smul hc).of_le (WithTop.coe_le_coe.mpr le_top)) (hs.mul_left)
  choose C _ h using hi
  refine ⟨max 1 (∑ i : Fin m → Fin n, C (List.ofFn i)), one_pos.trans_le (le_max_left ..),
    fun ξ => le_max_of_le_right ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_le_sum_pds
    (((contDiff_ft hc.continuous hs).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt))
    (pow_nonneg (brk_nonneg _) _)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun _ _ => h _ _)

end Booster

/-! ## Expansion and estimates for the smoother -/

namespace Patch

variable (p : Patch n)

def bfun : V n → ℂ := fun x => p.bump x

lemma bfun_smooth : ContDiff ℝ ∞ p.bfun :=
  Complex.ofRealCLM.contDiff.comp p.bump_smooth

lemma bump_compact : HasCompactSupport p.bump :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (Subset.trans p.bump_support Metric.ball_subset_closedBall)

lemma bfun_compact : HasCompactSupport p.bfun :=
  p.bump_compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero

lemma smooth_ft : ContDiff ℝ ∞ (ft p.bfun) :=
  contDiff_ft p.bfun_smooth.continuous p.bfun_compact

lemma ft_zero : ft p.bfun 0 = 1 := by
  simp [ft, bfun, integral_complex_ofReal, p.mass]

open Booster

private lemma profile_eq (k) (ξ) :
    p.profile k ξ =
      ∑ j : Node k, w j • ft p.bfun (d j • ((-1/8:ℝ) • ξ)) := by
  induction k generalizing ξ with
  | zero =>
    erw [sum0, w, d, one_smul, one_smul]
    rfl'
  | succ k ih =>
    have hs : p.profile (k+1) ξ = (1 - q k)⁻¹ •
        (p.profile k ξ - q k • p.profile k ((2:ℝ) • ξ)) := by rfl'
    rw [sumSucc, hs, ih, ih]
    simp only [d, w, mul_smul, ← Finset.smul_sum]
    simp only [smul_comm (2:ℝ)]
    rw [← smul_add, neg_smul, ← sub_eq_add_neg]

lemma μ_eq (k) (ξ) :
    p.μ k ξ = ∑ j : Node k, w j • ft p.bfun (-step j • ξ) := by
  rw [μ, profile_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul (-1 / 8 : ℝ), smul_smul, show d j * _ = -step j by rw [step]; ring]

lemma μ_zero (k) : p.μ k 0 = 1 := by
  have h : ∑ j : Node k, w j = 1 := by simpa using moment (Nat.zero_le k)
  simp only [μ_eq, smul_zero, ft_zero, ← Finset.sum_smul, h, one_smul]

lemma μ_neg (k ξ) : p.μ k (-ξ) = conj (p.μ k ξ) := by
  have h (η) : ft p.bfun (-η) = conj (ft p.bfun η) := by
    simpa +unfoldPartialApp [bfun] using ft_conj p.bfun (-η)
  simp only [μ_eq, map_sum, smul_neg, h, Complex.real_smul, map_mul, Complex.conj_ofReal]

private lemma termCD (j : Node k) :
    ContDiff ℝ ∞ (fun ξ : V n => ft p.bfun (-step j • ξ)) :=
  p.smooth_ft.fun_comp (contDiff_const_smul _)

lemma μ_smooth (k) : ContDiff ℝ ∞ (p.μ k) := by
  rw [funext (μ_eq p k)]
  exact ContDiff.sum fun _ _ => (p.termCD _).const_smul _

private lemma scaleJet {f : V n → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (ξ : V n) :
    iteratedFDeriv ℝ m (fun η => f (r • η)) ξ = r ^ m • iteratedFDeriv ℝ m f (r • ξ) := by
  let L : V n →L[ℝ] V n := r • .id ℝ (V n)
  change iteratedFDeriv ℝ m (f ∘ L) ξ = _
  rw [L.iteratedFDeriv_comp_right hf _ (WithTop.coe_le_coe.mpr le_top)]
  ext1 v
  have he := (iteratedFDeriv ℝ m f (r • ξ)).map_smul_univ (fun _ => r) v
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  exact he

private lemma step_brk (j : Node k) (ξ : V n) :
    step j * brk ξ ≤ brk (-step j • ξ) := by
  rw [neg_smul, brk_neg, ← le_inv_mul_iff₀ (step_pos j)]
  have hs : step j ≤ 1 := (step_le j).trans (by norm_num)
  simpa only [inv_smul_smul₀ (step_pos j).ne'] using
    brk_smul_le ((one_le_inv₀ (step_pos j)).mpr hs)
      (le_of_eq (abs_of_pos (inv_pos.mpr (step_pos j)))) (step j • ξ)

lemma μ_jet (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ξ, ‖iteratedFDeriv ℝ m (p.μ k) ξ‖ ≤ C / brk ξ ^ m := by
  obtain ⟨C, hC, h⟩ := jetDecay p.bfun_smooth p.bfun_compact m m
  refine ⟨cost 0 * C, mul_pos (cost_pos _) hC, fun k ξ => ?_⟩
  have ht (j : Node k) := (contDiff_infty.mp (p.termCD j) m).contDiffAt (x := ξ)
  rw [funext (μ_eq p k),
    iteratedFDeriv_fun_sum_apply (fun j _ => (ht j).const_smul _), mul_div_assoc]
  simp only [iteratedFDeriv_const_smul_apply' (ht _)]
  refine Booster.sum_le _ (div_nonneg hC.le (pow_nonneg (brk_nonneg _) _)) (fun j => ?_)
  rw [scaleJet p.smooth_ft, norm_smul, norm_pow, norm_neg, Real.norm_of_nonneg (step_pos j).le,
    le_div_iff₀ (pow_pos (brk_pos ξ) _), mul_comm (_ ^ m), mul_assoc, ← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (step_pos j).le
    (brk_nonneg ξ)) (step_brk j ξ) m) (norm_nonneg _)).trans (h _)

lemma μ_high (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ξ, ‖p.μ k ξ‖ ≤ C / (brk ξ / dyad k)^m := by
  obtain ⟨C, hC, h⟩ := decay (contDiff_infty.mp p.bfun_smooth m) p.bfun_compact
  refine ⟨cost 0 * (8^m * C), mul_pos (cost_pos _) (by positivity), fun k ξ => ?_⟩
  have hz : 0 < (brk ξ / dyad k)^m := pow_pos (div_pos (brk_pos _) (dyad_pos _)) _
  rw [μ_eq, mul_div_assoc]
  refine Booster.sum_le _ (div_nonneg (by positivity) hz.le) (fun j => ?_)
  rw [le_div_iff₀ hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (-step j • ξ)) (by positivity))
  rw [mul_left_comm (8^m), ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (brk_nonneg _) (dyad_pos _).le) ?_ _) (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (step_brk j ξ) (by norm_num))
  convert le_mul_of_one_le_left (div_nonneg (brk_nonneg ξ) (dyad_pos _).le) (d_range j).1 using 1
  unfold step
  ring

lemma μ_low (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, m ≤ k+1 → ∀ ξ, ‖1 - p.μ k ξ‖ ≤ C * (brk ξ / dyad k)^m := by
  obtain ⟨C, hC, h⟩ := jetDecay p.bfun_smooth p.bfun_compact m 0
  simp only [pow_zero, mul_one] at h
  refine ⟨cost m * C, mul_pos (cost_pos _) hC, fun k hk ξ => ?_⟩
  rw [μ_eq, norm_sub_rev, ← p.ft_zero, mul_assoc]
  simp_rw [neg_smul, ← smul_neg]
  exact Booster.approx (by simpa using norm_le_brk ξ) hm hk
    (fun _ _ => ⟨(contDiff_infty.mp p.smooth_ft m).contDiffAt, h _⟩)

end Patch

/-! ## Multiplier estimates

We often prove pointwise estimates in the ultrapower, i.e. work with arbitrary
nonstandard parameters and implicit constants. This is for convenience; our
bounds here are ordinary absolute uniform bounds (with fixed patch, dimension,
exponents). We write ratios of powers to keep the bookkeeping simple.
-/

namespace Dyadic

section
variable {x y : Hy ℝ} {a b : ℝ}

lemma powle (hx : Ev (0 < x)) (hy : Ev (0 < y)) (h : x ≲ y) (ha : 0 ≤ a) :
    x ^ a ≲ y ^ a := by
  obtain ⟨C, hC, h⟩ := h
  apply Bound.of_at (C ^ a)
  filter_upwards [hx, hy, h] with i hx hy h
  rw [abs_of_pos hx, abs_of_pos hy] at h
  rw [abs_of_pos (Real.rpow_pos_of_pos hx _), abs_of_pos (Real.rpow_pos_of_pos hy _),
      ← Real.mul_rpow hC.le hy.le]
  exact Real.rpow_le_rpow hx.le h ha

lemma poweq (hx : Ev (0 < x)) (hy : Ev (0 < y)) (h : x ≐ y) (a : ℝ) :
    x ^ a ≐ y ^ a := by
  rcases le_total 0 a with ha|ha
  · exact ⟨powle hx hy h.1 ha, powle hy hx h.2 ha⟩
  · ugrow [hx, hy, powle hx hy h.1 (neg_nonneg.mpr ha), powle hy hx h.2 (neg_nonneg.mpr ha)]

lemma powinc (hx : Ev (0 < x)) (h : 1 ≲ x) (ha : a ≤ b) : x ^ a ≲ x ^ b := by
  have : 1 ≲ x ^ (b-a) := by
    simpa using powle (.of_forall one_pos) hx h (sub_nonneg.mpr ha)
  ugrow [hx, this]

end

lemma between {x y z : Hy ℝ} (hx : Ev (0 < x)) (hy : Ev (0 < y)) {a b c : ℝ}
    (h₁ : z ≲ x ^ a / y ^ a) (h₂ : z ≲ x ^ c / y ^ c) (hab : a ≤ b) (hbc : b ≤ c) :
    z ≲ x ^ b / y ^ b := by
  rcases bound_total x y with h|h
  · ugrow [hx, hy, h₂, powle hx hy h (sub_nonneg.mpr hbc)]
  · ugrow [hx, hy, h₁, powle hy hx h (sub_nonneg.mpr hab)]

lemma bp (ξ : Hy (V n)) : Ev (0 < brk ξ) := .of_forall (brk_pos _)
lemma dp (k : Hy ℕ) : Ev (0 < dyad k) := .of_forall (dyad_pos _)
lemma bone (ξ : Hy (V n)) : 1 ≲ brk ξ :=
  .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _))
lemma done' (k : Hy ℕ) : 1 ≲ dyad k :=
  .of_le (.of_forall zero_le_one) (.of_forall (one_le_dyad _))

lemma dyad_cmp (k : Hy ℕ) : dyad (k+1) ≐ dyad k := by
  simp only [dyad_succ]
  ugrow []

lemma normBound {z : Hy ℂ} {a : Hy ℝ} {C : ℝ} (hC : 0 < C)
    (h : Ev (‖z‖ ≤ C * a)) : ‖z‖ ≲ a := by
  refine Bound.of_at C ?_
  filter_upwards [h] with i h
  rw [abs_of_nonneg (norm_nonneg _)]
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)

end Dyadic

namespace Patch

open Micro.Dyadic

variable (p : Patch n) (k : Hy ℕ) (ξ : Hy (V n)) {s : ℝ}

private lemma μ_nat (m : ℕ) :
    ‖p.μ k ξ‖ ≲ brk ξ ^ (-(m:ℝ)) / dyad k ^ (-(m:ℝ)) := by
  obtain ⟨C, hC, h⟩ := p.μ_high m
  apply normBound hC
  refine .of_forall ?_
  intro
  rw [← Real.div_rpow (brk_nonneg _) (dyad_pos _).le, Real.rpow_neg
    (div_nonneg (brk_nonneg _) (dyad_pos _).le), Real.rpow_natCast, ← div_eq_mul_inv]
  exact h ..

lemma μ_lim : ‖p.μ k ξ‖ ≲ 1 := by simpa using p.μ_nat k ξ 0

lemma μ_lt (hs : s ≤ 0) : ‖p.μ k ξ‖ ≲ brk ξ ^ s / dyad k ^ s :=
  between (bp _) (dp _) (p.μ_nat k ξ ⌈-s⌉₊) (p.μ_nat k ξ 0)
    (neg_le.mp (Nat.le_ceil (-s))) (by simpa using hs)

lemma sub_μ_lim : ‖1 - p.μ k ξ‖ ≲ 1 :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))).trans
    ((Bound.const _).add (p.μ_lim k ξ))

lemma sub_μ_lt (hs : 0 ≤ s) : ‖1 - p.μ k ξ‖ ≲ brk ξ ^ s / dyad k ^ s := by
  obtain ⟨m, hm⟩ := exists_nat_gt s
  by_cases hk : Ev (m ≤ k + 1)
  · refine between (bp _) (dp _) (by simpa using p.sub_μ_lim k ξ) ?_ hs hm.le
    have hm' := Nat.cast_pos.mp (lt_of_le_of_lt hs hm)
    obtain ⟨C, hC, h⟩ := p.μ_low hm'
    apply normBound hC
    filter_upwards [hk] with i hk
    rw [Real.rpow_natCast, Real.rpow_natCast, ← div_pow]
    exact h k hk _
  · have hd : dyad k ≲ dyad m :=
      .of_le (.of_forall (dyad_pos _).le) ((ev_not.mpr hk).mono fun hh =>
        dyad_mono (by omega))
    have hdb := hd.trans ((Bound.const _).trans (bone ξ))
    ugrow [bp ξ, dp k, p.sub_μ_lim k ξ, powle (dp k) (bp ξ) hdb hs]

private lemma prev_aux (s : ℝ) (g : ℂ → ℂ)
    (h : ∀ l : Hy ℕ, ‖g (p.μ l ξ)‖ ≲ brk ξ ^ s / dyad l ^ s)
    (h0 : ‖g 0‖ ≲ brk ξ ^ s) :
    ‖g (p.prev k ξ)‖ ≲ brk ξ ^ s / dyad k ^ s := by
  by_cases hk : Ev (k = 0)
  · refine h0.congr ?_ ?_
    · filter_upwards [hk] with i hi
      simp [prev, hi]
    · filter_upwards [hk] with i hi
      simp [hi, dyad_zero]
  · have hd : dyad k ≐ dyad (k-1) := by
      apply SameOrder.trans _ (dyad_cmp (k-1))
      apply SameOrder.of_ev_eq
      filter_upwards [ev_not.mpr hk] with i hi
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
    apply Bound.trans (Bound.of_ev_eq (y := ‖g (p.μ (k-1) ξ)‖) ?_)
    · simp only [div_eq_mul_inv] at h ⊢
      exact (h (k-1)).trans (.mul .rfl (poweq (dp _) (dp _) hd s).inv.2)
    · filter_upwards [ev_not.mpr hk] with i hi
      rw [prev, ite_eq_right hi]

lemma prev_lt (hs : s ≤ 0) : ‖p.prev k ξ‖ ≲ brk ξ ^ s / dyad k ^ s :=
  p.prev_aux k ξ s id (fun _ => p.μ_lt _ ξ hs) (by simp only [id_eq, norm_zero]; exact .zero)

lemma sub_prev_lt (hs : 0 ≤ s) : ‖1 - p.prev k ξ‖ ≲ brk ξ ^ s / dyad k ^ s :=
  p.prev_aux k ξ s (1 - ·) (fun _ => p.sub_μ_lt _ ξ hs)
    (by simpa using powinc (bp ξ) (bone ξ) hs)

section
variable {x y : Hy ℂ} {a b : Hy ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.zadd (hx : ‖x‖ ≲ a) (hy : ‖y‖ ≲ a) : ‖x+y‖ ≲ a :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans (hx.add hy)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.zsub (hx : ‖x‖ ≲ a) (hy : ‖y‖ ≲ a) : ‖x-y‖ ≲ a :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))).trans (hx.add hy)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.zmul (hx : ‖x‖ ≲ a) (hy : ‖y‖ ≲ b) : ‖x*y‖ ≲ a*b :=
  (Bound.of_ev_eq (.of_forall (norm_mul ..))).trans (hx.mul hy)
end

lemma δ_lt (s : ℝ) : ‖p.δ k ξ‖ ≲ brk ξ ^ s / dyad k ^ s := by
  rcases le_total s 0 with hs|hs
  · exact (p.μ_lt k ξ hs).zsub (p.prev_lt k ξ hs)
  · simpa only [δ, sub_sub_sub_cancel_left] using
      (p.sub_prev_lt k ξ hs).zsub (p.sub_μ_lt k ξ hs)

private lemma part_lt_aux {a b : Hy ℝ}
    (hx : ‖p.μ k ξ‖ ≲ a) (hy : ‖p.prev k ξ‖ ≲ a)
    (hx' : ‖1 - p.μ k ξ‖ ≲ b) (hy' : ‖1 - p.prev k ξ‖ ≲ b) :
    ‖p.part k ξ‖ ≲ a*b := by
  refine Bound.trans (Bound.of_ev_eq ?_) ((hx.zmul ((hx'.zadd hx').zadd hy')).zadd
    (hy.zmul ((hy'.zadd hy').zadd hx')))
  refine .of_forall ?_
  intro
  congr 1
  unfold part
  ring

lemma part_lt (s : ℝ) : ‖p.part k ξ‖ ≲ brk ξ ^ s / dyad k ^ s := by
  rcases le_total s 0 with hs|hs
  · simpa using p.part_lt_aux k ξ (p.μ_lt k ξ hs) (p.prev_lt k ξ hs)
      (p.sub_μ_lt k ξ le_rfl) (p.sub_prev_lt k ξ le_rfl)
  · simpa using p.part_lt_aux k ξ (p.μ_lt k ξ le_rfl) (p.prev_lt k ξ le_rfl)
      (p.sub_μ_lt k ξ hs) (p.sub_prev_lt k ξ hs)

end Patch

/-! ## A summable envelope -/

namespace Dyadic

/-- Summable dyadic envelope comparable to min(brk ξ / K, K / brk ξ). -/
def envelope (k : ℕ) (ξ : V n) : ℝ :=
  brk ξ * dyad k / ((brk ξ + dyad k) * (brk ξ + 2 * dyad k))

lemma envelope_pos (k : ℕ) (ξ : V n) : 0 < envelope k ξ := by
  have := brk_pos ξ
  have := dyad_pos k
  unfold envelope
  positivity

lemma envelope_sum_range (N : ℕ) (ξ : V n) :
    ∑ k ∈ Finset.range N, envelope k ξ ≤ 1 := by
  have hξ := brk_pos ξ
  have hs (k : ℕ) :
      envelope k ξ = brk ξ / (brk ξ + dyad k) - brk ξ / (brk ξ + dyad (k+1)) := by
    rw [envelope, dyad_succ, mul_comm (dyad k) 2]
    have := dyad_pos k
    field_simp
    ring
  simp_rw [hs]
  rw [Finset.sum_range_sub']
  have := dyad_pos N
  refine (sub_le_self _ (by positivity)).trans ?_
  rw [dyad_zero, div_le_one (by positivity)]
  exact le_add_of_nonneg_right zero_le_one

lemma envelope_summable (ξ : V n) : Summable fun k => envelope k ξ :=
  summable_of_sum_range_le (fun _ => (envelope_pos ..).le) (fun _ => envelope_sum_range _ ξ)

lemma envelope_tsum (ξ : V n) : ∑' k, envelope k ξ ≤ 1 :=
  le_of_tendsto' (envelope_summable ξ).hasSum.tendsto_sum_nat (fun _ => envelope_sum_range _ ξ)

lemma envelope_sum (s : Finset ℕ) (ξ : V n) : ∑ k ∈ s, envelope k ξ ≤ 1 :=
  ((envelope_summable ξ).sum_le_tsum s (fun _ _ => (envelope_pos ..).le)).trans
    (envelope_tsum ξ)

lemma envelope_le (k : ℕ) (ξ : V n) : envelope k ξ ≤ 1 := by
  simpa using envelope_sum {k} ξ

lemma envelope_small {k : Hy ℕ} {ξ : Hy (V n)} (h : brk ξ ≲ dyad k) :
    brk ξ / dyad k ≐ envelope k ξ := by
  unfold envelope
  ugrow [bp ξ, dp k, h]

lemma envelope_big {k : Hy ℕ} {ξ : Hy (V n)} (h : dyad k ≲ brk ξ) :
    dyad k / brk ξ ≐ envelope k ξ := by
  unfold envelope
  ugrow [bp ξ, dp k, h]

/-! ## Annular multipliers -/

lemma unif {I : Type*} {f g : I → ℝ} (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i : Hy I, f i ≲ g i) : ∃ C : ℝ, 0 < C ∧ ∀ i, f i ≤ C * g i := by
  obtain ⟨C, hC, H⟩ := uniformizeBound (fun _ => True) f g (fun i _ => h i)
  refine ⟨C, hC, fun i => ?_⟩
  rw [← abs_of_nonneg (hg i)]
  exact (le_abs_self _).trans (ev_const.mp H i trivial)

lemma unif₂ {I J : Type*} {f g : I → J → ℝ} (hg : ∀ i j, 0 ≤ g i j)
    (h : ∀ (i : Hy I) (j : Hy J), f i j ≲ g i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, f i j ≤ C * g i j := by
  simpa only [Prod.forall] using unif (f := fun x : I × J => f x.1 x.2)
    (g := fun x => g x.1 x.2) (fun _ => hg ..) (fun _ => h ..)

/-- Pointwise multiplier bound by a power of the frequency ratio. -/
def Rate (m : ℕ → V n → ℂ) (s : ℝ) : Prop :=
  ∀ (k : Hy ℕ) (ξ : Hy (V n)), ‖m k ξ‖ ≲ brk ξ ^ s / dyad k ^ s

/-- Rapid decay at both ends of the frequency ratio. -/
def Annular (m : ℕ → V n → ℂ) : Prop := ∀ s, Rate m s

abbrev mult (m : ℕ → V n → ℂ) (k : ℕ) : Op (Λ n) (Λ n) :=
  diagOp (fun l => m k (freq l))

variable {σ : ℕ → V n → ℂ} {s t : ℝ}

lemma Rate.coeff (h : Rate σ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ξ, ‖σ k ξ‖ ≤ C * (brk ξ ^ s / dyad k ^ s) :=
  unif₂ (fun _ _ => div_nonneg (Real.rpow_nonneg (brk_nonneg _) _)
    (Real.rpow_nonneg (dyad_pos _).le _)) h

lemma Rate.bd (h : Rate σ (s - t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, Bd (sob s) (sob t) (mult σ k) (C * dyad k ^ (t-s)) := by
  have hc : ∃ C : ℝ, 0 < C ∧ ∀ k ξ, brk ξ ^ t * ‖σ k ξ‖ ≤
      C * (dyad k ^ (t-s) * brk ξ ^ s) :=
    unif₂ (fun _ _ => mul_nonneg (Real.rpow_nonneg (dyad_pos _).le _)
        (Real.rpow_nonneg (brk_nonneg _) _))
      (fun k ξ => by ugrow [h k ξ, bp ξ, dp k])
  obtain ⟨C, hC, h⟩ := hc
  refine ⟨C, hC, fun k => bd_diagOp (mul_nonneg hC.le
    (Real.rpow_nonneg (dyad_pos _).le _)) fun l => ?_⟩
  rw [mul_assoc]
  exact h ..

lemma Annular.conj (h : Annular σ) : Annular (star σ) :=
  fun s k ξ => by simpa only [Pi.star_apply, norm_star] using h s k ξ

lemma Annular.maps (h : Annular σ) (s t : ℝ) (k : ℕ) :
    Maps (sob s) (sob t) (mult σ k) :=
  let ⟨_, _, h⟩ := (h (s-t)).bd
  (h k).maps

lemma Annular.rapid (h : Annular σ) {u : Arr (Λ n)} (hu : Distr u) (k) :
    Rapid (mult σ k u) :=
  let ⟨s, hu⟩ := hu
  fun t => (h.maps s t k).ap hu

lemma Annular.price (h : Annular σ) (s : ℝ) (k : Hy ℕ) (ξ : Hy (V n)) :
    dyad k ^ s * ‖σ k ξ‖ ≲ brk ξ ^ s * envelope k ξ := by
  rcases bound_total (brk ξ) (dyad k) with h'|h'
  · ugrow [bp ξ, dp k, h (s+1) k ξ, envelope_small h']
  · ugrow [bp ξ, dp k, h (s-1) k ξ, envelope_big h']

lemma Annular.l1 (h : Annular σ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ (S : Finset ℕ),
      ∑ k ∈ S, dyad k ^ s * ‖σ k ξ‖ ≤ C * brk ξ ^ s := by
  obtain ⟨C, hC, h⟩ := unif₂ (f := fun k ξ => dyad k ^ s * ‖σ k ξ‖)
    (g := fun k ξ => brk ξ ^ s * envelope k ξ) (h := h.price s) (fun _ _ =>
    mul_nonneg (Real.rpow_nonneg (brk_nonneg _) _) (envelope_pos ..).le)
  refine ⟨C, hC, fun ξ S => (Finset.sum_le_sum (fun k (_ : k ∈ S) => h k ξ)).trans ?_⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg hC.le (Real.rpow_nonneg (brk_nonneg _) _))
    (envelope_sum ..)

lemma Annular.summable (h : Annular σ) (ξ : V n) :
    Summable (fun k => σ k ξ) := by
  obtain ⟨C, _, h⟩ := h.l1 0
  simp only [Real.rpow_zero, one_mul, mul_one] at h
  exact (summable_of_sum_le (fun _ => norm_nonneg _) (h ξ)).of_norm

/-- ℓ² analysis estimate for annular multipliers at the dyadic scales. -/
lemma Annular.square (h : Annular σ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Arr (Λ n)} {A}, Ball (sob s) u A →
      ∀ S : Finset ℕ, ∑ k ∈ S, (dyad k ^ s * wnorm 1 (mult σ k u))^2 ≤ (C*A)^2 := by
  obtain ⟨C, hC, hc⟩ := h.l1 s
  refine ⟨C, hC, ?_⟩
  intro u A hu S
  have he (k : ℕ) : Fits 1 (mult σ k u) := by
    rw [← sob_zero]; exact (h.maps ..).ap hu.fits
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hu.fits.self.nonneg hu.wnorm_le 2) (sq_nonneg _))
  simp only [mul_pow]
  refine hasSum_le (fun i => ?_) (hasSum_sum fun k _ =>
    ((he k).energy.mul_left ((dyad k ^ s)^2))) (hu.fits.energy.mul_left _)
  simp only [Wt.one_apply, one_mul, ← mul_pow, mult, diagOp_apply, norm_mul, ← mul_assoc]
  have hn (k) : 0 ≤ dyad k ^ s * ‖σ k (freq i)‖ * ‖u i‖ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (dyad_pos _).le _) (norm_nonneg _)) (norm_nonneg _)
  refine (Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => hn k)).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hn k) ?_ _)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hc (freq i) S) (norm_nonneg _)

/-- Synthesis estimate. -/
lemma Annular.synthesis (h : Annular σ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) {u : ℕ → Arr (Λ n)} {A : ℕ → ℝ} {R},
      (∀ k ∈ S, Ball 1 (u k) (A k)) → 0 ≤ R → ∑ k ∈ S, (dyad k ^ s * A k)^2 ≤ R^2 →
      Ball (sob s) (∑ k ∈ S, mult σ k (u k)) (C*R) := by
  obtain ⟨C, hC, hc⟩ := h.conj.square (-s)
  refine ⟨C, hC, ?_⟩
  intro S u A R hu hR hA
  refine .of_dual fun v _ hv => ?_
  rw [← sob_neg] at hv
  let w (k) := mult (star σ) k v
  have hw (k) : Fits 1 (w k) := by rw [← sob_zero]; exact (h.conj.maps ..).ap hv.fits
  rw [pair_sum_right]
  calc
    _ ≤ ∑ k ∈ S, (dyad k ^ (-s) * wnorm 1 (w k)) * (dyad k ^ s * A k) := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun k hk => ?_)
      have hpair : pair (w k) (u k) = pair v (mult σ k (u k)) := by
        change pair (diagOp (star (fun l => σ k (freq l))) v) (u k) = _
        rw [pair_diagOp, star_star]
      rw [← hpair, mul_mul_mul_comm, ← Real.rpow_add (dyad_pos _), neg_add_cancel,
        Real.rpow_zero, one_mul]
      exact (hw k).self.pair_le_one (hu k hk)
    _ ≤ C * R := by
      apply le_of_sq_le_sq _ (mul_nonneg hC.le hR)
      rw [mul_pow]
      have hc := hc hv S
      rw [mul_one] at hc
      exact (Finset.sum_mul_sq_le_sq_mul_sq ..).trans
        (mul_le_mul hc hA (by positivity) (sq_nonneg _))

end Dyadic

/-! ## Patch operators and telescoping -/

lemma tendsto_dyad : Tendsto dyad atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

lemma summable_inv_dyad : Summable fun k => (dyad k)⁻¹ := by
  simp only [dyad, ← inv_pow]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

namespace Patch

open Micro.Dyadic

variable (p : Patch n) {s t : ℝ} {u : Arr (Λ n)}

lemma rate_μ (hs : s ≤ 0) : Rate p.μ s := fun _ _ => p.μ_lt _ _ hs

lemma rate_sub_μ (hs : 0 ≤ s) : Rate (fun k ξ => 1 - p.μ k ξ) s :=
  fun _ _ => p.sub_μ_lt _ _ hs

lemma annular_δ : Annular p.δ := fun _ _ _ => p.δ_lt ..

lemma annular_part : Annular p.part := fun _ _ _ => p.part_lt ..

lemma bd_low (h : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, Bd (sob s) (sob t) (p.low k) (C * dyad k ^ (t-s)) :=
  (p.rate_μ (sub_nonpos.mpr h)).bd

lemma bd_sub_low (h : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      Bd (sob s) (sob t) (LinearMap.id - p.low k) (C * dyad k ^ (t-s)) := by
  obtain ⟨C, hC, h⟩ := (p.rate_sub_μ (sub_nonneg.mpr h)).bd
  refine ⟨C, hC, fun k => (h k).congr fun u _ => funext fun l => ?_⟩
  simp [mult, low, diagOp_apply, sub_mul]

lemma maps_low (k : ℕ) (s t : ℝ) : Maps (sob s) (sob t) (p.low k) :=
  let ⟨_, _, h⟩ := p.bd_low (le_max_left s t)
  (h k).maps.wmono le_rfl (sob_mono (le_max_right ..))

lemma rapid_low (k : ℕ) (hu : Distr u) : Rapid (p.low k u) :=
  let ⟨_, hu⟩ := hu
  fun _ => (p.maps_low ..).ap hu

lemma rapid_band (k : ℕ) (hu : Distr u) : Rapid (p.band k u) :=
  p.annular_δ.rapid hu k

lemma rapid_partner (k : ℕ) (hu : Distr u) : Rapid (p.partner k u) :=
  p.annular_part.rapid hu k

lemma prev_zero (ξ) : p.prev 0 ξ = 0 := by simp [prev]
lemma prev_succ (k ξ) : p.prev (k+1) ξ = p.μ k ξ := by simp [prev]

lemma prev_neg (k ξ) : p.prev k (-ξ) = conj (p.prev k ξ) := by
  cases k <;> simp [prev_zero, prev_succ, μ_neg]

lemma δ_neg (k ξ) : p.δ k (-ξ) = conj (p.δ k ξ) := by
  simp [δ, μ_neg, prev_neg]

lemma part_neg (k ξ) : p.part k (-ξ) = conj (p.part k ξ) := by
  simp [part, μ_neg, prev_neg, map_ofNat]

lemma flip_low (k : ℕ) (u : Arr (Λ n)) :
    flipConj (p.low k u) = p.low k (flipConj u) := by
  ext1; simp [low, flipConj_apply, diagOp_apply, freq_neg, μ_neg]

lemma flip_band (k : ℕ) (u : Arr (Λ n)) :
    flipConj (p.band k u) = p.band k (flipConj u) := by
  ext1; simp [band, flipConj_apply, diagOp_apply, freq_neg, δ_neg]

lemma flip_partner (k : ℕ) (u : Arr (Λ n)) :
    flipConj (p.partner k u) = p.partner k (flipConj u) := by
  ext1; simp [partner, flipConj_apply, diagOp_apply, freq_neg, part_neg]

lemma tendsto_μ (ξ) : Tendsto (fun k => p.μ k ξ) atTop (𝓝 1) := by
  obtain ⟨C, _, h⟩ := (p.rate_sub_μ zero_le_one).coeff
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.rpow_one] at h
  refine squeeze_zero (g := fun k => C * (brk ξ / dyad k)) (fun _ => dist_nonneg) (fun k => ?_) ?_
  · rw [dist_comm, dist_eq_norm]
    exact h k ξ
  · simpa using (tendsto_const_nhds (x := brk ξ)).div_atTop tendsto_dyad |>.const_mul C

lemma tendsto_prev (ξ) : Tendsto (fun k => p.prev k ξ) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [prev_succ] using p.tendsto_μ ξ

lemma sum_δ (k ξ) : ∑ j ∈ Finset.range k, p.δ j ξ = p.prev k ξ := by
  simp only [δ, ← prev_succ]
  rw [Finset.sum_range_sub (fun j => p.prev j ξ), prev_zero, sub_zero]

lemma hasSum_δ (ξ) : HasSum (fun k => p.δ k ξ) 1 := by
  have h := p.annular_δ.summable ξ
  have ht := h.hasSum.tendsto_sum_nat
  simp only [sum_δ] at ht
  rw [← tendsto_nhds_unique ht (p.tendsto_prev ξ)]
  exact h.hasSum

lemma tendsto_part_δ (ξ) :
    Tendsto (fun k => ∑ j ∈ Finset.range k, p.part j ξ * p.δ j ξ) atTop (𝓝 1) := by
  let f (z : ℂ) := 3*z^2 - 2*z^3
  have he (k) : p.part k ξ * p.δ k ξ = f (p.prev (k+1) ξ) - f (p.prev k ξ) := by
    rw [prev_succ, part, δ]; dsimp only [f]; ring
  simp_rw [he, Finset.sum_range_sub (fun j => f (p.prev j ξ))]
  rw [show (1:ℂ) = f 1 - f 0 by norm_num [f]]
  exact (((show Continuous f from (continuous_const.mul (continuous_id.pow _)).sub
    (continuous_const.mul (continuous_id.pow _))).tendsto _).comp (p.tendsto_prev ξ)).sub_const _

end Patch

end Micro

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
