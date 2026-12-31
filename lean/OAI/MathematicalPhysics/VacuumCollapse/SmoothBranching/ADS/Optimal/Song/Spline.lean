module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.Euclidean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Lipschitz commutator estimate by positive-square splines

If a bounded operator `T` commutes with the ambient coordinates of the sphere
up to given error, it commutes up to comparable error with a multiplier given
by a piecewise smooth function with **matching first jets** across the equator.
See `spline`.

The estimates are independent of the norm of `T`. Use that a piecewise smooth
`C¹` function of one variable, with compact support, is a superposition of
positive-part squares (Taylor's formula with remainder, including any jump in
its second derivative). And the commutator with a positive-part square of
a coordinate has the desired estimate by an elementary geometric-series
argument in the operator algebra. Iterate in ambient variables one at a time,
starting with the last coordinate (which defines the interface). This
sidesteps any need for global high derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

section

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

@[expose] public def coord (i : Fin 4) : C(S3, ℝ) := ⟨fun q => q.1 i, (continuous_apply i).comp continuous_subtype_val⟩

private lemma decay {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    x / (1 + x)^n ≤ 1 / (n+1 : ℝ) := by
  obtain ⟨h0, h1⟩ := hx
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
  linarith

private lemma decay' {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (1 - x)^n * x ≤ 1 / (n+1 : ℝ) := by
  refine le_trans ?_ (decay hx n)
  obtain ⟨h0, h1⟩ := hx
  rw [mul_comm, le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_right h0
    (pow_le_one₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith))

variable (ρ : C(S3, ℝ) →ₐ[ℝ] A) (hρ : ∀ g, ‖ρ g‖ ≤ ‖g‖) (T : A)
include hρ

private lemma cross (p q : C(S3, ℝ)) (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) (h : p*q = 0) :
    ‖ρ p * T * ρ q‖ ≤ ‖⁅T, ρ (p-q)⁆‖ := by
  let a (n : ℕ) := (1-p)^n * p
  have pos (x) : 0 < 1 + q x := add_pos_of_pos_of_nonneg one_pos (hq x).1
  let b (n : ℕ) : C(S3, ℝ) := ⟨fun x => q x / (1+q x)^n, q.continuous.div
    ((continuous_const.add q.continuous).pow n) (fun x => (pow_pos (pos x) n).ne')⟩
  let r (n : ℕ) := 1 / (n+1 : ℝ)
  have r0 (n) : 0 ≤ r n := by unfold r; positivity
  have ha (n) : ‖ρ (a n)‖ ≤ r n := by
    refine le_trans (hρ _) (((a n).norm_le (r0 _)).mpr ?_)
    intro x
    simp only [a, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.sub_apply,
      ContinuousMap.one_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr (hp x).2) n) (hp x).1)]
    exact decay' (hp x) n
  have hb (n) : ‖ρ (b n)‖ ≤ r n := by
    refine le_trans (hρ _) (((b n).norm_le (r0 _)).mpr ?_)
    intro x
    change ‖q x / _‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (hq x).1 (pow_pos (pos x) n).le)]
    exact decay (hq x) n
  have ea (n) : ρ (a (n+1)) = ρ (a n) - ρ (a n) * ρ (p-q) := by
    rw [← map_mul, ← map_sub]; congr 1
    unfold a; rw [pow_succ, mul_sub _ p, mul_assoc _ p q, h]
    ring
  have eb (n) : ρ (b n) = ρ (b (n+1)) - ρ (p-q) * ρ (b (n+1)) := by
    rw [← map_mul, ← map_sub]; congr 1
    ext x
    change q x / _ = q x / _ - (p x - q x) * (q x / _)
    have hx : p x * q x = 0 := congrArg (fun f : C(S3, ℝ) => f x) h
    rw [← mul_div_assoc, sub_mul, hx, pow_succ]
    have := pos x
    field_simp
    ring
  have bound (n m) (v : A) : ‖ρ (a n) * v * ρ (b m)‖ ≤ r n * ‖v‖ * r m :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _))) (hb m)
        (norm_nonneg _) (mul_nonneg (r0 _) (norm_nonneg _)))
  let w n := ‖ρ (a n) * T * ρ (b n)‖
  let D := ⁅T, ρ (p-q)⁆
  have step (n) : w n - w (n+1) ≤ r n * ‖D‖ - r (n+1) * ‖D‖ := by
    rw [← sub_mul, show r n - r (n+1) = r n * r (n+1) by
      unfold r; push_cast; field_simp; ring, mul_right_comm]
    unfold w
    refine le_trans (norm_sub_norm_le _ _) ?_
    apply le_trans _ (bound n (n+1) D)
    rw [ea n, eb n, ← norm_neg (_ * D * _), sub_mul, sub_mul, mul_sub, sub_sub_sub_cancel_left]
    simp only [D, Ring.lie_def, mul_sub, sub_mul, neg_sub, mul_assoc]
    exact le_rfl
  have rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have wt : Tendsto w atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => bound n n T) ?_
    simpa using (rt.mul_const ‖T‖).mul rt
  have mono : Monotone (fun n => w n - r n * ‖D‖) := monotone_nat_of_le_succ
    (fun n => by linarith only [step n])
  have hf := ge_of_tendsto' (wt.sub (rt.mul_const ‖D‖)) (fun n => mono n.zero_le)
  have b0 : b 0 = q := by ext; simp [b]
  simpa [w, b0, r, a, D] using hf

private lemma posSquare (p q : C(S3, ℝ)) (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) (h : p*q = 0) :
    ‖⁅T, ρ (p*p)⁆‖ ≤ 4 * ‖⁅T, ρ (p-q)⁆‖ := by
  let D := ⁅T, ρ (p-q)⁆
  have h' : q*p = 0 := (mul_comm ..).trans h
  have key : ⁅T, ρ (p*p)⁆ =
      (ρ p * D - ρ q * T * ρ p) + (D * ρ p + ρ p * T * ρ q) := by
    unfold D
    have zz : ρ p * ρ q = 0 := by rw [← map_mul, h, map_zero]
    have : ρ q * ρ p = 0 := by rw [← map_mul, h', map_zero]
    simp only [map_mul, Ring.lie_def, map_sub, mul_sub, sub_mul]
    rw [mul_assoc T (ρ q), this, ← mul_assoc (ρ p) (ρ q), zz]
    noncomm_ring
  have cut : ‖ρ p‖ ≤ 1 := le_trans (hρ _) ((p.norm_le zero_le_one).mpr
    fun x => (Real.norm_of_nonneg (hp x).1).trans_le (hp x).2)
  rw [key, show 4 * ‖D‖ = (‖D‖ + ‖D‖) + (‖D‖ + ‖D‖) by ring]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) cut)) ?_))
    ((norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) cut))
      (cross ρ hρ T p q hp hq h))))
  refine (cross ρ hρ T q p hq hp h').trans ?_
  rw [← neg_sub p q, map_neg, Ring.lie_def, mul_neg, neg_mul, neg_sub_neg,
    norm_sub_rev]
  exact le_rfl

private def kernel (i : Fin 4) (t : ℝ) : C(S3, ℝ) :=
  ⟨fun x => max (coord i x - t) 0 ^ 2 / 2, by fun_prop⟩

omit hρ in
public lemma coord_bound (i) (x) : |coord i x| ≤ 1 :=
  (norm_le_pi_norm x.1 i).trans ((norm_le_rad _).trans_eq (rad_eq_one.mpr x.2))

private def err (hρ : ∀ g, ‖ρ g‖ ≤ ‖g‖) : C(S3, ℝ) →L[ℝ] A :=
  let F := ρ.toLinearMap.mkContinuous 1 (by simpa using hρ)
  (((ContinuousLinearMap.mul ℝ A) T).comp F) -
  (((ContinuousLinearMap.mul ℝ A).flip T).comp F)

private lemma err_const (c : ℝ) : err ρ T hρ (c • (1 : C(S3, ℝ))) = 0 := by
  rw [map_smul]
  change c • (T * ρ 1 - ρ 1 * T) = 0
  rw [map_one, mul_one, one_mul, sub_self, smul_zero]

private lemma kernel_bound (i : Fin 4) {t} (ht : t ∈ Icc (-2 : ℝ) 2) :
    ‖kernel i t‖ ≤ 8 ∧ ‖err ρ T hρ (kernel i t)‖ ≤ 8 * ‖err ρ T hρ (coord i)‖ := by
  let p : C(S3, ℝ) := ⟨fun x => max (coord i x - t) 0 / 4, by fun_prop⟩
  let q : C(S3, ℝ) := ⟨fun x => max (t - coord i x) 0 / 4, by fun_prop⟩
  rcases ht with ⟨ht1,ht2⟩
  have le (x : ℝ) (h : x ≤ 4) : max x 0 / 4 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_max_right ..) (by norm_num),
     div_le_one_of_le₀ (max_le h (by norm_num)) (by norm_num)⟩
  have hp (x) : p x ∈ Icc (0 : ℝ) 1 := le _ (by linarith [(abs_le.mp (coord_bound i x)).2])
  have hq (x) : q x ∈ Icc (0 : ℝ) 1 := le _ (by linarith [(abs_le.mp (coord_bound i x)).1])
  have pq : p*q = 0 := by
    ext x
    change max _ 0 / 4 * (max _ 0 / 4) = (0 : ℝ)
    rcases le_total (coord i x) t with hx|hx
    · rw [max_eq_right (sub_nonpos.mpr hx), zero_div, zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr hx), zero_div, mul_zero]
  have eq : p-q = (1/4 : ℝ) • (coord i - t • (1 : C(S3, ℝ))) := by
    ext x
    change max _ 0 / 4 - max _ 0 / 4 = 1/4 * (coord i x - t * 1)
    rcases le_total (coord i x) t with hx|hx <;>
      rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)] <;> ring
  rw [show kernel i t = (8 : ℝ) • (p*p) by
    ext x; change _ ^ 2 / 2 = (8 : ℝ) * ((_ / 4) * (_ / 4)); ring]
  constructor
  · have h : ‖p‖ ≤ 1 := (p.norm_le zero_le_one).mpr
      fun x => (Real.norm_of_nonneg (hp x).1).trans_le (hp x).2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h).trans h))
  · rw [map_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ((posSquare ρ hρ T p q hp hq pq).trans ?_) (by norm_num)
    change 4 * ‖err ρ T hρ (p-q)‖ ≤ _
    rw [eq, map_smul, map_sub, err_const, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num), ← mul_assoc]
    norm_num

section
omit hρ
open intervalIntegral

private lemma expand
    (i : Fin 4) (u : Bool → ℕ → ℝ → C(S3, ℝ)) (f : C(S3, ℝ))
    (hc : ∀ b, Continuous (u b 3))
    (hd : ∀ b k t q, HasDerivAt (fun s => u b k s q) (u b (k+1) t q) t)
    (hz : ∀ k, u false k (-2) = 0)
    (hs : ∀ k ≤ 1, u false k 0 = u true k 0)
    (hf : ∀ q, f q = u (decide (0 ≤ coord i q)) 0 (coord i q) q) :
    f = ((∫ t in (-2)..0, kernel i t * u false 3 t) +
      ∫ t in (0 : ℝ)..2, kernel i t * u true 3 t)
      + (kernel i 0 * u true 2 0 - kernel i 0 * u false 2 0) := by
  ext q
  let x := coord i q
  let poly b (t : ℝ) := u b 0 t q + (x-t) * u b 1 t q + ((x-t)^2 / 2) * u b 2 t q
  let g b t := kernel i t * u b 3 t
  have gc b : Continuous (g b) := by
    refine Continuous.mul ?_ (hc b)
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous (fun p : ℝ × S3 => max (coord i p.2 - p.1) 0 ^ 2 / 2)
    fun_prop
  let ev := ContinuousMap.evalCLM ℝ (M := ℝ) q
  let bill b a d := (∫ t in a..d, ev (g b t))
  have ii b a d : IntervalIntegrable (fun t => ev (g b t)) MeasureTheory.volume a d :=
    (ev.continuous.comp (gc b)).intervalIntegrable ..
  have pay b a d : (∫ t in a..d, g b t) q = bill b a d :=
    (ev.intervalIntegral_comp_comm ((gc b).intervalIntegrable a d)).symm
  have lo b {a d} (ha : a ≤ x) (hd' : d ≤ x) :
      bill b a d = poly b d - poly b a := by
    refine integral_eq_sub_of_hasDerivAt (fun t ht => ?_) (ii b a d)
    have he : HasDerivAt (fun s => x-s) (-1) t := (hasDerivAt_id' _).const_sub _
    refine (((hd b 0 t q).add (he.mul (hd b 1 t q))).add
      (((he.pow 2).div_const 2).mul (hd b 2 t q))).congr_deriv ?_
    change _ = max (x-t) 0 ^ 2 / 2 * u b 3 t q
    rw [max_eq_left (sub_nonneg.mpr (ht.2.trans (max_le ha hd')))]
    rw [Pi.pow_apply]
    ring
  have hi b {a d} (ha : x ≤ a) (hd' : x ≤ d) : bill b a d = 0 := by
    unfold bill
    refine (integral_congr (g := fun _ => 0) (fun t ht => ?_)).trans ?_
    · change max (x-t) 0 ^ 2 / 2 * u b 3 t q = 0
      rw [max_eq_right (sub_nonpos.mpr ((le_min ha hd').trans ht.1))]
      simp
    · simp
  have mid b {a d} (ha : a ≤ x) (hd' : x ≤ d) :
      bill b a d = u b 0 x q - poly b a := by
    have sp : bill b a x + bill b x d = bill b a d :=
      integral_add_adjacent_intervals (ii b a x) (ii b x d)
    rw [← sp, lo b ha le_rfl, hi b le_rfl hd']
    simp [poly]
  have bot : poly false (-2) = 0 := by simp [poly, hz]
  rw [hf q]
  change u (decide (0 ≤ x)) 0 x q =
    (∫ t in (-2)..0, g false t) q + (∫ t in (0 : ℝ)..2, g true t) q +
      (max (x-0) 0 ^ 2 / 2 * u true 2 0 q - max (x-0) 0 ^ 2 / 2 * u false 2 0 q)
  rw [pay, pay, sub_zero]
  have bot' : -2 ≤ x := (show (-2 : ℝ) ≤ -1 by norm_num).trans
    (abs_le.mp (coord_bound i q)).1
  have top : x ≤ 2 := (abs_le.mp (coord_bound i q)).2.trans (by norm_num)
  by_cases hx : 0 ≤ x
  · rw [decide_eq_true hx, lo false bot' hx, bot, mid true hx top, max_eq_left hx]
    unfold poly
    rw [hs 0 (by decide), hs 1 (by decide), sub_zero]
    ring
  · rw [decide_eq_false hx, mid false bot' (le_of_not_ge hx), bot,
      hi true (le_of_not_ge hx) top, max_eq_right (le_of_not_ge hx)]
    simp

end

private def goodHalf : Bool → ℝ → Prop
  | false, x => x ≤ 0
  | true, x => 0 ≤ x

private lemma step [CompleteSpace A] {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (m : ℕ)
    (i : Fin 4) (hi : ‖err ρ T hρ (coord i)‖ ≤ D)
    (u : Bool → ℕ → ℝ → C(S3, ℝ)) (f : C(S3, ℝ))
    (hc : ∀ b, Continuous (u b 3))
    (hd : ∀ b k t q, HasDerivAt (fun s => u b k s q) (u b (k+1) t q) t)
    (hz : ∀ k, u false k (-2) = 0)
    (hs : ∀ k ≤ 1, u false k 0 = u true k 0)
    (hf : ∀ q, f q = u (decide (0 ≤ coord i q)) 0 (coord i q) q)
    (hu : ∀ b k, k ≤ 3 → ∀ t, goodHalf b t → ‖u b k t‖ ≤ M ∧
      ‖err ρ T hρ (u b k t)‖ ≤ 96^m * (D*M)) :
    ‖err ρ T hρ f‖ ≤ 96^(m+1) * (D*M) := by
  let L := err ρ T hρ
  let B := 96^m * (D*M)
  have prod (p q) : L (p * q) = L p * ρ q + ρ p * L q := by
    change T * ρ _ - ρ _ * T =
      (T * ρ p - ρ p * T) * ρ q + ρ p * (T * ρ q - ρ q * T)
    rw [map_mul]; noncomm_ring
  have dm : D*M ≤ B := le_mul_of_one_le_left (mul_nonneg hD hM)
    (one_le_pow₀ (by norm_num))
  have fee b k (hk : k ≤ 3) t (ht : t ∈ Icc (-2 : ℝ) 2) (hg : goodHalf b t) :
      ‖L (kernel i t * u b k t)‖ ≤ 16*B := by
    obtain ⟨ks,kp⟩ := kernel_bound ρ hρ T i ht
    obtain ⟨us,up⟩ := hu b k hk t hg
    rw [prod, show 16*B = 8*B + 8*B by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_mul_le ..).trans
      (mul_le_mul ((hρ _).trans ks) up (norm_nonneg _) (by norm_num))))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left dm (by norm_num))
    rw [← mul_assoc]
    exact (norm_mul_le ..).trans (mul_le_mul
      (kp.trans (mul_le_mul_of_nonneg_left hi (by norm_num))) ((hρ _).trans us)
      (norm_nonneg _) (by positivity))
  have avg b a d (ht : ∀ t ∈ uIoc a d, t ∈ Icc (-2 : ℝ) 2 ∧ goodHalf b t) :
      ‖L (∫ t in a..d, kernel i t * u b 3 t)‖ ≤ (16*B) * |d-a| := by
    have ck : Continuous (kernel i) := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous (fun p : ℝ × S3 => max (coord i p.2 - p.1) 0 ^ 2 / 2)
      fun_prop
    have cu : Continuous (fun t => kernel i t * u b 3 t) := ck.mul (hc b)
    rw [← L.intervalIntegral_comp_comm (cu.intervalIntegrable a d)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t h => fee b 3 le_rfl t (ht t h).1 (ht t h).2)
  rw [expand i u f hc hd hz hs hf, map_add, map_add, map_sub]
  have z : 0 ∈ Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  refine (norm_add_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add (avg false _ _ ?_) (avg true _ _ ?_)))
    ((norm_sub_le ..).trans (add_le_add
      (fee true 2 (by decide) 0 z le_rfl)
      (fee false 2 (by decide) 0 z le_rfl)))).trans ?_)
  · rw [uIoc_of_le z.1]
    exact fun _ h => ⟨⟨h.1.le, h.2.trans z.2⟩, h.2⟩
  · rw [uIoc_of_le z.2]
    exact fun _ h => ⟨⟨z.1.trans h.1.le, h.2⟩, h.1.le⟩
  · rw [sub_zero, zero_sub, neg_neg, abs_of_pos (by norm_num)]
    rw [pow_succ', mul_assoc 96]
    change _ ≤ 96*B
    exact le_of_eq (by ring)

private def pin (m : ℕ) (z : V 4) (q : S3) : V 4 :=
  fun i => if i.val < m then q.1 i else z i

private lemma ambient [CompleteSpace A] {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (price : ∀ i, ‖err ρ T hρ (coord i)‖ ≤ D)
    (m : ℕ) (i : Fin 4) (hi : i.val = m-1) (z : V 4)
    (u : Bool → List (Fin 4) → V 4 → ℝ)
    (hc : ∀ b w, Continuous (u b w))
    (hd : ∀ b w (x : V 4) j t, HasDerivAt (fun s => u b w (Function.update x j s))
      (u b (j :: w) (Function.update x j t)) t)
    (hz : ∀ b w (x : V 4) j, x j = -2 → u b w x = 0)
    (hs : ∀ (x : V 4), x i = 0 → ∀ w, w.length ≤ 1 → u false w x = u true w x)
    (hb : ∀ b w (x : V 4), (∀ j : Fin 4, m ≤ j.val → x j = z j) →
      goodHalf b (x i) → w.length ≤ 3*m → ‖u b w x‖ ≤ M)
    (f : C(S3, ℝ)) (hf : ∀ q, f q = u (decide (0 ≤ pin m z q i)) [] (pin m z q)) :
    ‖f‖ ≤ M ∧ ‖err ρ T hρ f‖ ≤ 96^m * (D*M) := by
  induction m generalizing i z u f
  all_goals
    constructor
    · refine (f.norm_le hM).mpr ?_
      intro q
      rw [hf q]
      apply hb
      · intro j hj; exact ite_eq_right (not_lt.mpr hj)
      · generalize pin _ _ q i = t
        by_cases ht : 0 ≤ t
        · rw [decide_eq_true ht]; exact ht
        · rw [decide_eq_false ht]; exact le_of_not_ge ht
      · exact Nat.zero_le _
  case zero =>
    have eq : f = (u (decide (0 ≤ z i)) [] z) • (1 : C(S3, ℝ)) := by
      ext q; rw [hf q, show pin 0 z q = z by ext j; simp [pin]]
      simp
    rw [eq, err_const, norm_zero]
    positivity
  case succ m ih =>
    have hi' : i.val = m := hi
    let path q t := Function.update (pin (m+1) z q) i t
    have cp : Continuous (fun p : ℝ × S3 => path p.2 p.1) := by
      refine continuous_pi (fun j => ?_)
      by_cases h : j = i
      · simpa only [path,h,Function.update_self] using (continuous_fst (X := ℝ) (Y := S3))
      simp only [path, Function.update_of_ne h, pin]
      split
      · exact (coord j).continuous.comp continuous_snd
      · exact continuous_const
    let v (b : Bool) (k : ℕ) (t : ℝ) : C(S3, ℝ) :=
      ⟨fun q => u b (List.replicate k i) (path q t),
        (hc _ _).comp (cp.comp (continuous_const.prodMk continuous_id))⟩
    refine step ρ hρ T hD hM m i (price _) v f ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun b => ContinuousMap.continuous_of_continuous_uncurry _ ((hc _ _).comp cp)
    · intro b k t q
      exact hd _ _ _ _ _
    · intro k
      ext q; exact hz _ _ _ i (Function.update_self ..)
    · intro k hk; ext q
      exact hs _ (Function.update_self ..) _ (by simpa)
    · intro q
      rw [hf, ← show pin (m+1) z q i = coord i q from ite_eq_left (by omega)]
      change _ = u _ [] (Function.update _ i _)
      rw [Function.update_eq_self]
    intro b k hk t ht
    refine ih ⟨m-1, by omega⟩ rfl (Function.update z i t)
      (fun _ w => u b (w ++ List.replicate k i)) (fun _ _ => hc _ _)
      (fun _ _ _ _ _ => hd _ _ _ _ _) (fun _ _ => hz _ _) (fun _ _ _ _ => rfl)
      ?_ _ ?_
    · intro _ w x hx _ hw
      apply hb
      · intro j hj
        rw [hx j (by omega), Function.update_of_ne (by rintro rfl; omega)]
      · rw [hx i (by omega), Function.update_self]; exact ht
      · rw [List.length_append, List.length_replicate]; omega
    · intro q
      change u _ _ (path q t) = _
      refine congrArg (u b _) ?_
      ext j
      by_cases h : j = i
      · subst j; simp only [pin, path, Function.update_self, ite_eq_right (by omega : ¬ i.val < m)]
      simp only [path, Function.update_of_ne h, pin]
      simp only [show (j.val < m+1) ↔ j.val < m by omega]

omit hρ

private def annulus : Set (V 4) := rad ⁻¹' (Icc (1/2) (3/2))

private lemma annulus_compact : IsCompact annulus :=
  (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ h => h.2)

private lemma annulus_ne {x} (hx : x ∈ annulus) : x ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.1)

private def band (x : V 4) : ℝ :=
  Real.smoothTransition (2 * rad x ^ 2 - 1) * Real.smoothTransition (2 - rad x ^ 2)

private lemma band_out {x : V 4} (hx : x ∉ annulus) : band x = 0 := by
  unfold band
  by_cases h : 1/2 ≤ rad x
  · have : 3/2 < rad x := lt_of_not_ge (fun g => hx ⟨h,g⟩)
    rw [Real.smoothTransition.zero_of_nonpos (show 2 - rad x^2 ≤ 0 by nlinarith), mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos
      (show 2 * rad x^2 - 1 ≤ 0 by nlinarith [rad_nonneg x]), zero_mul]

private lemma band_cm : Cm (flat 4) ∞ band :=
  cm_flat_iff.mpr ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_sq_rad).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_sq_rad)))

private def extend (f : S3 → ℝ) (x : V 4) := band x * f (sph.toSph x)

private lemma extend_eq (f : S3 → ℝ) (q : S3) : extend f q.1 = f q := by
  unfold extend band
  rw [rad_eq_one.mpr q.2]
  norm_num
  exact congrArg f (sph.toSph_incl _)

private lemma extend_out (f) {x : V 4} (hx : x ∉ annulus) : extend f =ᶠ[𝓝 x] 0 :=
  (annulus_compact.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy =>
    by rw [extend, band_out hy, zero_mul]; rfl

private lemma extend_cm {f} (hf : Cm S3 ∞ f) : Cm (flat 4) ∞ (extend f) := by
  intro x
  by_cases hx : x ∈ annulus
  · exact (band_cm x).mul ((hf _).comp x (sph.cdAt_toSph (annulus_ne hx)))
  · exact cmAt_const.congr_of_eventuallyEq (extend_out _ hx)

private def jet (f) (w) := frDs (flat 4) (flatFr 4) w (extend f)

private lemma jet_out (f) {x : V 4} (hx : x ∉ annulus) (w) : jet f w x = 0 := by
  unfold jet
  rw [frDs_congr _ _ (extend_out _ hx), frDs_zero]
  rfl

private lemma n_le (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private lemma jet_bound (n : ℕ) :
    ∃ L, 0 ≤ L ∧ ∀ f, Cm S3 ∞ f → ∀ x ∈ annulus, ∀ w, w.length ≤ n →
      ‖jet f w x‖ ≤ L * qNorm n f (sph.toSph x) := by
  let flat := isDFrame_flat 4
  obtain ⟨C,hC,h⟩ := flat.exists_frNorm_comp S3.isDFrame ℝ annulus_compact
    (k := n) (fun _ hx => sph.cdAt_toSph (annulus_ne hx))
  have B := band_cm.of_le (n_le n)
  refine ⟨2^n * frSup (SmoothBranching.flat 4) (flatFr 4) n band annulus * C,
    mul_nonneg (mul_nonneg (by positivity) frSup_nonneg) hC.le,
    fun f hf x hx w hw => ?_⟩
  have hf' := (hf (sph.toSph x)).of_le (n_le n)
  have hc := hf'.comp x (sph.cdAt_toSph (annulus_ne hx))
  refine (norm_frDs_le_frNorm hw).trans ((flat.frNorm_mul (B x) hc).trans ?_)
  rw [mul_assoc _ C]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (flat.frNorm_le_frSup annulus_compact (fun x _ => B x) hx) (by positivity))
    (h x hx _ hf') frNorm_nonneg (mul_nonneg (by positivity) frSup_nonneg)

private lemma jet_cm {f} (hf : Cm S3 ∞ f) (w) : Cm (flat 4) ∞ (jet f w) :=
  (extend_cm hf).frDs (isDFrame_flat 4) w (by
    change (↑(⊤ : ℕ∞) + ↑(w.length : ℕ∞) : ℕ∞ω) ≤ _
    rw [← WithTop.coe_add, top_add])

private lemma jet_diff {f} (hf : Cm S3 ∞ f) (w) (x : V 4) (i) (t) :
    HasDerivAt (fun s => jet f w (Function.update x i s))
      (jet f (i::w) (Function.update x i t)) t := by
  have d := (cm_flat_iff.mp (jet_cm hf w)).differentiable (by decide)
  change HasDerivAt _ (frD _ _ i (jet f w) _) _
  rw [frD_flat]
  exact (d _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)

private lemma jet_sub {f g} (hf : Cm S3 ∞ f) (hg : Cm S3 ∞ g) (w) (x) :
    jet (f - g) w x = jet f w x - jet g w x := by
  have he : extend (f-g) = _ := funext (fun y => mul_sub (band y) (f (sph.toSph y)) (g (sph.toSph y)))
  unfold jet
  rw [he]
  exact (isDFrame_flat 4).frDs_sub _ ((extend_cm hf x).of_le (n_le _))
    ((extend_cm hg x).of_le (n_le _))

@[expose] public def Splined (f : C(S3, ℝ)) (M : ℝ) : Prop :=
  ∃ south north : S3 → ℝ, Cm S3 ∞ south ∧ Cm S3 ∞ north ∧
    (∀ q, S3.z q ≤ 0 → qNorm 12 south q ≤ M ∧ f q = south q) ∧
    (∀ q, 0 ≤ S3.z q → qNorm 12 north q ≤ M ∧ f q = north q) ∧
    (∀ q, S3.z q = 0 → ∀ w, w.length ≤ 1 → Qderivs w south q = Qderivs w north q)

/-- Bounded commutator estimate from coordinates. -/
public lemma spline (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : C(S3, ℝ) →ₐ[ℝ] A), (∀ g, ‖ρ g‖ ≤ ‖g‖) →
      ∀ (T : A) (D : ℝ), 0 ≤ D → (∀ i, ‖⁅T, ρ (coord i)⁆‖ ≤ D) →
      ∀ (f) (M : ℝ), 0 ≤ M → Splined f M →
      ‖⁅T, ρ f⁆‖ ≤ C * D * M := by
  obtain ⟨L,hL,fee⟩ := jet_bound 12
  obtain ⟨B,hB,low⟩ := jet_bound 1
  refine ⟨96^4 * L, mul_nonneg (by positivity) hL, ?_⟩
  intro ρ hρ T D hD ht f M hM hf
  obtain ⟨s,n,hs,hn,south,north,seam⟩ := hf
  let u : Bool → S3 → ℝ | false => s | true => n
  have uc b : Cm S3 ∞ (u b) := by cases b; exact hs; exact hn
  have sign (x) (hx : x ∈ annulus) : S3.z (sph.toSph x) = (rad x)⁻¹ * x 3 :=
    congrFun (sph.incl_toSph (annulus_ne hx)) 3
  have lm := mul_nonneg hL hM
  rw [show 96^4 * L * D * M = 96^4 * (D * (L*M)) by ring]
  refine (ambient ρ hρ T hD lm ht 4 3 rfl 0 (fun b => jet (u b))
    (fun b w => (jet_cm (uc b) w).continuous) (fun b => jet_diff (uc b))
    ?_ ?_ ?_ f ?_).2
  · intro b w x i hx; apply jet_out
    intro he
    have h := (norm_le_pi_norm x i).trans ((norm_le_rad _).trans he.2)
    rw [hx] at h; norm_num at h
  · intro x hz w hw
    by_cases hx : x ∈ annulus
    · have z : S3.z (sph.toSph x) = 0 := by rw [sign x hx, hz, mul_zero]
      have zq : qNorm 1 (s-n) (sph.toSph x) ≤ 0 := by
        apply frNorm_le_iff.mpr
        intro v hv
        have e := S3.isDFrame.frDs_sub v ((hs _).of_le (n_le _))
          ((hn (sph.toSph x)).of_le (n_le _))
        rw [show s-n = fun q => s q - n q from rfl, e]
        exact (norm_eq_zero.mpr (sub_eq_zero.mpr (seam _ z v hv))).le
      apply sub_eq_zero.mp
      change jet s _ _ - jet n _ _ = _
      rw [← jet_sub hs hn]
      apply norm_eq_zero.mp; apply le_antisymm _ (norm_nonneg _); exact ((low _ (hs.sub hn) x hx w hw).trans
        (mul_nonpos_of_nonneg_of_nonpos hB zq))
    · rw [jet_out _ hx, jet_out _ hx]
  · intro b w x _ hg hw
    by_cases hx : x ∈ annulus
    · refine (fee _ (uc b) x hx w hw).trans (mul_le_mul_of_nonneg_left ?_ hL)
      have h := inv_nonneg.mpr (rad_nonneg x)
      cases b
      · exact (south _ ((sign _ hx).trans_le (mul_nonpos_of_nonneg_of_nonpos h hg))).1
      · exact (north _ ((mul_nonneg h hg).trans_eq (sign _ hx).symm)).1
    · rw [jet_out _ hx, norm_zero]
      exact lm
  · intro q
    rw [show pin 4 0 q = q.1 by ext i; exact ite_eq_left i.isLt]
    change f q = extend (u (decide (0 ≤ S3.z q))) _
    rw [extend_eq]
    by_cases h : 0 ≤ S3.z q
    · rw [decide_eq_true h]; exact (north _ h).2
    · rw [decide_eq_false h]; exact (south _ (le_of_not_ge h)).2

end

/-! ## Inverse-frequency commutator estimates

We work with bounded operators only, representing the order drop
by factorization through a bounded operator `J` (inverse frequency).
`tame` gives both a bounded `[J⁻¹,f]` and an order drop for `[T,f]`
via the preceding estimate. Here `T` only needs to be bounded and
have order-drop commutators with the coordinates.

Use `Lδ=(J+iδ)⁻¹` and apply the bounded commutator estimate to
`Lδ` and `T Lδ`.
-/

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
local notation "Op" => X →L[ℂ] X

private lemma factor {J M : Op} (hd : DenseRange J)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖M x‖ ≤ C * ‖J x‖) :
    ∃ U : Op, ‖U‖ ≤ C ∧ M = U * J := by
  refine ⟨M.toLinearMap.extendOfNorm J.toLinearMap,
    LinearMap.opNorm_extendOfNorm_le hd hC h, ?_⟩
  ext x
  exact (LinearMap.extendOfNorm_eq hd ⟨_,h⟩ x).symm

omit [CompleteSpace X] in
private lemma dual_test {v : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖⟪x, v⟫_ℂ‖ ≤ ‖x‖ * r) : ‖v‖ ≤ r := by
  specialize h v
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  nlinarith

private lemma sandwich {J M : Op} (hd : DenseRange J) (hj : star J = J)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖⟪x, M y⟫_ℂ‖ ≤ ‖J x‖ * (C * ‖J y‖)) :
    ∃ U : Op, ‖U‖ ≤ C ∧ M = J * U * J := by
  have one y : ‖M y‖ ≤ ‖J‖ * C * ‖J y‖ := by
    refine dual_test (by positivity) (fun x => (h x y).trans ?_)
    rw [mul_assoc ‖J‖, mul_left_comm ‖x‖, ← mul_assoc ‖J‖]
    exact mul_le_mul_of_nonneg_right (J.le_opNorm _) (by positivity)
  obtain ⟨U,-,eq⟩ := factor hd (by positivity) one
  have two x : ‖star U x‖ ≤ C * ‖J x‖ := by
    refine dual_test (by positivity) (fun y => ?_)
    refine hd.induction_on y (isClosed_le
      ((continuous_id.inner continuous_const).norm) (continuous_norm.mul continuous_const))
      (fun y => ?_)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      norm_inner_symm, ← mul_apply_eq_comp, ← eq, mul_left_comm ‖J y‖,
      mul_comm ‖J y‖, mul_left_comm C]
    exact h ..
  obtain ⟨V,hv,v⟩ := factor hd hC two
  refine ⟨star V, (norm_star _).trans_le hv, ?_⟩
  rw [eq, ← hj, ← star_mul, hj, ← v, star_star]

private def shift (J : Op) (d : ℝ) : Op := J + ((d : ℂ) * Complex.I) • 1

private lemma shift_bound {J : Op} (hj : star J = J) (d : ℝ) (x : X) :
    ‖J x‖ ≤ ‖shift J d x‖ ∧ |d| * ‖x‖ ≤ ‖shift J d x‖ := by
  have hc : (⟪J x, x⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp ((inner_conj_symm ..).trans
      (IsSelfAdjoint.isSymmetric hj x x).symm)
  have he : ‖shift J d x‖ ^ 2 = ‖J x‖^2 + (|d| * ‖x‖)^2 := by
    change ‖J x + (_ : ℂ) • x‖ ^ 2 = _
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, norm_mul, Complex.norm_I,
      Complex.norm_real]
    simp [hc]
  have hp := norm_nonneg (shift J d x)
  constructor <;> nlinarith

private lemma shift_star {J : Op} (hj : star J = J) (d : ℝ) :
    star (shift J d) = shift J (-d) := by
  simp [shift, hj, mul_comm]

private lemma resolvent {J : Op} (hj : star J = J) {d : ℝ} (hd : 0 < d) :
    ∃ L : Op, L * shift J d = 1 ∧ shift J d * L = 1 ∧ ‖J * L‖ ≤ 1 ∧ ‖L * J‖ ≤ 1 := by
  let K := shift J d
  have hK : DenseRange K := by
    have : K.range.topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, K.orthogonal_range,
        ← ContinuousLinearMap.star_eq_adjoint, shift_star hj d]
      apply eq_bot_iff.mpr
      intro x (hx : shift J (-d) x = 0)
      have h := (shift_bound hj (-d) x).2
      rw [hx, norm_zero, abs_neg, abs_of_pos hd] at h
      exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hd) (norm_nonneg _))
    intro x; change x ∈ K.range.topologicalClosure
    rw [this]; trivial
  have cheap x : ‖(1 : Op) x‖ ≤ d⁻¹ * ‖K x‖ := by
    rw [← mul_le_mul_iff_right₀ hd, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    simpa [abs_of_pos hd] using (shift_bound hj d x).2
  obtain ⟨L,-,hl⟩ := factor hK (by positivity) cheap
  have cancel (P Q : Op) (h : P*K=Q*K) : P=Q := by
    ext x
    exact hK.induction_on x (isClosed_eq P.continuous Q.continuous)
      (fun x => DFunLike.congr_fun h x)
  have hr : K*L=1 := cancel _ _ (by rw [mul_assoc, ← hl, mul_one, one_mul])
  have bd : ‖J * L‖ ≤ 1 := (J*L).opNorm_le_bound zero_le_one (fun x =>
    (shift_bound hj d (L x)).1.trans (by
      change ‖(K*L) x‖ ≤ _; rw [hr, one_mul]; exact le_rfl))
  have k : J * K = K * J := by
    unfold K shift; rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  have jl : L * J = J * L :=
    cancel _ _ (by rw [mul_assoc, k, mul_assoc, ← mul_assoc L, ← hl, one_mul, mul_one])
  exact ⟨L,hl.symm,hr,bd,by rw [jl]; exact bd⟩

/-- Cost of commuting packed multipliers with inverse frequency. The second
conclusion is quantified in `T`, with antecedents at scale `D`. -/
public lemma tame [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    (ρ : C(S3, ℝ) →ₐ[ℝ] (X →L[ℂ] X)) (hρ : ∀ g, ‖ρ g‖ ≤ ‖g‖)
    {J : X →L[ℂ] X} (hj : star J = J) (hd : DenseRange J)
    (hq : ∀ i, ∃ U, ⁅ρ (coord i), J⁆ = J * U * J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f M, 0 ≤ M → Splined f M →
      (∃ U, ‖U‖ ≤ C*M ∧ ⁅ρ f,J⁆ = J * U * J) ∧
      (∀ (T : X →L[ℂ] X) D, ‖T‖ ≤ D →
        (∀ i, ∃ W, ‖W‖ ≤ D ∧ ⁅T, ρ (coord i)⁆ = W*J) →
        ∃ W, ‖W‖ ≤ C*M*D ∧ ⁅T,ρ f⁆ = W*J) := by
  choose V hV using hq
  let B := ∑ i, ‖V i‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  let : NormedAlgebra ℝ (X →L[ℂ] X) := { norm_smul_le := norm_smul_le }
  obtain ⟨A,hA,sp⟩ := spline (X →L[ℂ] X)
  let C := A*B + A*(B+1)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro f M hM hf
  have reg (d : ℝ) (pos : 0 < d) :
      (∀ x y, ‖⟪x, ⁅ρ f, J⁆ y⟫_ℂ‖ ≤ ‖shift J (-d) x‖ * (C*M * ‖shift J d y‖)) ∧
      (∀ (T : Op) D, ‖T‖ ≤ D →
        (∀ i, ∃ W, ‖W‖ ≤ D ∧ ⁅T, ρ (coord i)⁆ = W*J) →
        ∀ y, ‖⁅T,ρ f⁆ y‖ ≤ C*M*D * ‖shift J d y‖) := by
    obtain ⟨L,ls,sl,jl,lj⟩ := resolvent hj pos
    have com (g) : ⁅L,ρ g⁆ = L * ⁅ρ g,J⁆ * L := by
      have swap : ⁅ρ g,J⁆ = ⁅ρ g,shift J d⁆ := by
        simp only [Ring.lie_def, shift, mul_add, add_mul, mul_smul_comm,
          smul_mul_assoc, one_mul, mul_one, add_sub_add_right_eq_sub]
      rw [swap, Ring.lie_def, Ring.lie_def, mul_sub, sub_mul,
        ← mul_assoc L _ (ρ g), ls, one_mul, ← mul_assoc L, mul_assoc (L * _), sl, mul_one]
    have lq i : ‖⁅L,ρ (coord i)⁆‖ ≤ B := by
      rw [com, hV, ← mul_assoc L, ← mul_assoc L, mul_assoc _ J L]
      refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) jl).trans ?_)
      exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) lj).trans
        (Finset.single_le_sum (f := fun i => ‖V i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))
    have lf := sp ρ hρ L B hB lq f M hM hf
    constructor
    · intro x y
      have eq : ⁅ρ f,J⁆ = shift J d * (⁅L,ρ f⁆ * shift J d) := by
        rw [com, mul_assoc _ L, ls, mul_one, ← mul_assoc, sl, one_mul]
      have lp : ‖⁅L,ρ f⁆‖ ≤ C*M := lf.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM)
      rw [eq, mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, shift_star hj]
      exact (norm_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ lp _) (norm_nonneg _))
    intro T D td tq y
    have hD := (norm_nonneg _).trans td
    have leib g : ⁅T*L,ρ g⁆ = T*⁅L,ρ g⁆ + ⁅T,ρ g⁆*L := by
      simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
      abel
    have tlq i : ‖⁅T*L,ρ (coord i)⁆‖ ≤ D*B + D := by
      obtain ⟨W,hw,w⟩ := tq i
      rw [leib,w,mul_assoc]
      exact (norm_add_le ..).trans (add_le_add
        ((norm_mul_le ..).trans (mul_le_mul td (lq _) (norm_nonneg _) hD))
        ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) jl).trans hw)))
    have tl := sp ρ hρ (T*L) _ (by positivity) tlq f M hM hf
    have tf : ‖⁅T,ρ f⁆ * L‖ ≤ C*M*D := by
      rw [← sub_eq_of_eq_add' (leib _)]
      refine (norm_sub_le ..).trans ((add_le_add tl
        ((norm_mul_le ..).trans (mul_le_mul td lf (norm_nonneg _) hD))).trans ?_)
      exact le_of_eq (by unfold C; ring)
    have h := ContinuousLinearMap.le_of_opNorm_le _ tf (shift J d y)
    rwa [← mul_apply_eq_comp, mul_assoc,ls,mul_one] at h
  have plus x : Tendsto (fun d => ‖shift J d x‖) (𝓝 (0 : ℝ)) (𝓝 ‖J x‖) := by
    change Tendsto (fun d : ℝ => ‖J x + ((d : ℂ)* Complex.I) • x‖) _ _
    simpa using (tendsto_const_nhds (x := J x) |>.add
      (((Complex.continuous_ofReal.tendsto 0).mul_const Complex.I).smul_const x)).norm
  constructor
  · refine sandwich hd hj (by positivity) fun x y => ?_
    have minus : Tendsto (fun d => ‖shift J (-d) x‖) (𝓝 (0 : ℝ)) (𝓝 ‖J x‖) :=
      (plus x).comp (by simpa using (continuous_neg.tendsto (0:ℝ)))
    exact ge_of_tendsto ((minus.mul ((plus y).const_mul (C*M))).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun d h => (reg d (show d ∈ Ioi 0 from h)).1 x y)
  · intro T D td tq
    have := (norm_nonneg _).trans td
    refine factor hd (by positivity) fun y =>
      ge_of_tendsto (((plus y).const_mul _).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun d h => (reg d (show d ∈ Ioi 0 from h)).2 T D td tq y)

/-! ## A couple of Hilbert extension tools -/

variable {ι : Type}
section
omit [CompleteSpace X]

@[expose] public def Total (x : ι → X) : Prop :=
  Dense (Submodule.span ℂ (range x) : Set X)

public lemma Total.induct {x : ι → X} (h : Total x)
    {P : X → Prop} (closed : IsClosed {w | P w}) (base : ∀ i, P (x i))
    (zero : P 0) (add : ∀ v w, P v → P w → P (v+w))
    (smul : ∀ (c : ℂ) v, P v → P (c • v)) (z : X) : P z := by
  refine closure_minimal ?_ closed (h z)
  intro v hv
  exact Submodule.span_induction (p := fun w _ => P w)
    (by rintro _ ⟨i,rfl⟩; exact base _) zero
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) hv

public lemma Total.inner_ext {x : ι → X} (h : Total x)
    {v w : X} (eq : ∀ i, ⟪x i,v⟫_ℂ = ⟪x i,w⟫_ℂ) : v = w := by
  apply ext_inner_left ℂ
  refine h.induct (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) eq (by simp) ?_ ?_
  · intro a b ha hb; simp [inner_add_left,ha,hb]
  · intro c a ha; simp [inner_smul_left,ha]

public lemma Total.op_ext {x : ι → X} (h : Total x) {P Q : Op}
    (eq : ∀ i, P (x i) = Q (x i)) : P = Q := by
  ext v
  exact h.induct (isClosed_eq P.continuous Q.continuous) eq (by simp)
    (by intro a b ha hb; rw [map_add,map_add,ha,hb])
    (by intro c a ha; rw [map_smul,map_smul,ha]) v

public lemma Total.matrix_ext {x : ι → X} (h : Total x) {P Q : Op}
    (eq : ∀ i j, ⟪x i,P (x j)⟫_ℂ = ⟪x i,Q (x j)⟫_ℂ) : P = Q :=
  h.op_ext fun j => h.inner_ext fun i => eq i j

end

public lemma Total.gram {x : ι → X} (h : Total x) {κ : Type} [Fintype κ]
    (y : κ → ι → X)
    (gram : ∀ i j, ⟪x i,x j⟫_ℂ = ∑ k, ⟪y k i, y k j⟫_ℂ)
    (k : κ) :
    ∃ T : Op, ‖T‖ ≤ 1 ∧ ∀ i, T (x i) = y k i := by
  let a := Finsupp.linearCombination ℂ x
  let b k := Finsupp.linearCombination ℂ (y k)
  have g (u : ι →₀ ℂ) : ⟪a u,a u⟫_ℂ = ∑ j, ⟪b j u,b j u⟫_ℂ := by
    simp only [a,b,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,gram,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hd : DenseRange a := by
    change Dense (a.range : Set X)
    unfold a; rw [Finsupp.range_linearCombination]
    exact h
  have hb u : ‖b k u‖ ≤ 1 * ‖a u‖ := by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have gn := congrArg Complex.re (g u)
    simp only [map_sum, ← RCLike.re_to_complex, inner_self_eq_norm_sq] at gn
    rw [gn]
    exact Finset.single_le_sum (f := fun j => ‖b j u‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  refine ⟨(b k).extendOfNorm a, LinearMap.opNorm_extendOfNorm_le hd zero_le_one hb, fun i => ?_⟩
  have e := LinearMap.extendOfNorm_eq (f := b k) hd ⟨1,hb⟩ (Finsupp.single i 1)
  have s (f : ι → X) : Finsupp.linearCombination ℂ f (Finsupp.single i 1) = f i :=
    (Finsupp.linearCombination_single ..).trans (one_smul ..)
  simpa only [a,b,s] using e

omit [CompleteSpace X]

variable [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]

public lemma Total.smooth {x : ι → X} (h : Total x)
    (U V : ℝ → (X →L[ℂ] X)) (bd : ∀ t, ‖V t‖ ≤ 1)
    (base : ∀ i,
      (∀ t, HasDerivAt (fun s => U s (x i)) (V t (x i)) t) ∧ Continuous (fun s => V s (x i))) :
    ∀ y, (∀ t, HasDerivAt (fun s => U s y) (V t y) t) ∧ Continuous (fun s => V s y) := by
  let P y := (∀ t, HasDerivAt (fun s => U s y) (V t y) t) ∧ Continuous (fun s => V s y)
  refine h.induct (P := P) ?_ base ?_ ?_ ?_
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    let l := 𝓝[{z | P z}] y
    have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
    have un : TendstoUniformly (fun z s => V s z) (fun s => V s y) l := by
      rw [Metric.tendstoUniformly_iff]
      intro ε pos
      refine ((Metric.eventually_nhds_iff_ball.mpr ⟨ε,pos,?_⟩)).filter_mono nhdsWithin_le_nhds
      intro z hz s
      rw [dist_eq_norm, ← map_sub]
      refine ((V s).le_opNorm _).trans_lt ((mul_le_of_le_one_left
        (norm_nonneg _) (bd s)).trans_lt ?_)
      rwa [← dist_eq_norm, dist_comm]
    have ev : ∀ᶠ z in l, P z := eventually_mem_nhdsWithin
    exact ⟨hasDerivAt_of_tendstoUniformly un (ev.mono fun _ => And.left)
      (fun t => ((U t).continuous.tendsto y).mono_left nhdsWithin_le_nhds),
      un.continuous (ev.mono fun _ => And.right).frequently⟩
  · unfold P; simp only [map_zero]; exact ⟨fun t => hasDerivAt_const _ _, continuous_const⟩
  · intro z w hz hw
    unfold P; simp only [map_add]
    exact ⟨fun t => (hz.1 t).add (hw.1 t), hz.2.add hw.2⟩
  · intro c z hz
    unfold P; simp only [map_smul]
    exact ⟨fun t => (hz.1 t).const_smul c, hz.2.const_smul c⟩

public lemma product_deriv (U : ℝ → (X →L[ℂ] X)) (y : ℝ → X) (t : ℝ)
    (ct : ∀ z, ContinuousAt (fun s => U s z) t) (bd : ∀ s, ‖U s‖ ≤ 1)
    {v w : X} (hv : HasDerivAt (fun s => U s (y t)) v t) (hw : HasDerivAt y w t) :
    HasDerivAt (fun s => U s (y s)) (v + U t w) t := by
  have f : Tendsto (fun s => U s (slope y t s - w)) (𝓝[≠] t) (𝓝 0) := by
    refine squeeze_zero_norm (fun s => ((U s).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (bd s))) ?_
    simpa using ((hasDerivAt_iff_tendsto_slope.mp hw).sub_const w).norm
  rw [hasDerivAt_iff_tendsto_slope, ← zero_add (U t w)]
  refine ((hasDerivAt_iff_tendsto_slope.mp hv).add
    (f.add ((ct w).tendsto.mono_left nhdsWithin_le_nhds))).congr' (Eventually.of_forall fun s => ?_)
  rw [map_sub, sub_add_cancel, slope_def_module, slope_def_module,
    slope_def_module, (U s).map_smul_of_tower, map_sub, ← smul_add]
  congr 1
  abel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song
