module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
open Filter Real
open scoped ContDiff Topology

variable {t y : ℝ}

def Y (t : ℝ) := π * exp (2*t)

lemma Y_pos (t : ℝ) : 0 < Y t := by unfold Y; positivity

lemma dY (t : ℝ) : HasDerivAt Y (2 * Y t) t := by
  convert! ((((hasDerivAt_id' t).const_mul 2).exp).const_mul π) using 1
  dsimp only [Y]; ring

lemma Y_strictMono : StrictMono Y := by
  intro t s h
  unfold Y
  gcongr

lemma Y_lower (ht : 0 ≤ t) : π ≤ Y t := by
  simpa [Y] using Y_strictMono.monotone ht

/-- Square frequency, zero-based. -/
def m (j : ℕ) := ((j:ℝ)+1)^2

lemma one_le_m (j : ℕ) : 1 ≤ m j := one_le_pow₀ (by simp)

def S (k : ℕ) (y : ℝ) := ∑' j, m j ^ k * exp (-(m j * y))

open HurwitzKernelBounds in
lemma sumS (k : ℕ) (hy : 0 < y) :
    HasSum (fun j => m j ^ k * exp (-(m j * y))) (S k y) := by
  apply Summable.hasSum
  refine (summable_f_nat (2*k) 1 (div_pos hy pi_pos)).congr fun j => ?_
  rw [f_nat, pow_mul, m]
  congr 2
  field_simp

lemma dS (k : ℕ) (hy : 0 < y) : HasDerivAt (S k) (-S (k+1) y) y := by
  obtain ⟨a, ha, hay⟩ := exists_between hy
  rw [← ((sumS _ hy).neg.tsum_eq)]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun j t => m j ^ k * exp (-(m j * t)))
    (g' := fun j t => -(m j ^ (k+1) * exp (-(m j * t))))
    (sumS (k+1) ha).summable (isOpen_Ioi (a := a)) isPreconnected_Ioi
    ?_ ?_ hay (sumS k hy).summable hay
  · intro j t _
    convert! (((hasDerivAt_id' t).const_mul (m j)).neg.exp.const_mul (m j ^ k)) using 1
    dsimp
    ring
  · intro j t (ht : a < t)
    have : 0 ≤ m j := zero_le_one.trans (one_le_m j)
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr

lemma smooth (k : ℕ) : ContDiff ℝ ∞ (fun t => S k (Y t)) := by
  have d (l : ℕ) (x) : HasDerivAt (fun t => S l (Y t)) (-S (l+1) (Y x) * (2*Y x)) x :=
    (dS l (Y_pos x)).comp x (dY x)
  apply contDiff_infty.2
  intro n
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (d k x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun x => (d k x).differentiableAt, ?_, ?_⟩
    · intro h; simp at h
    rw [show deriv _ = _ from funext fun x => (d k x).deriv]
    exact (ih _).neg.mul (by unfold Y; fun_prop)

def f (t : ℝ) := S 0 (Y t)
def fp (t : ℝ) := -(2 * Y t * S 1 (Y t))

/-- `f'' + f'` -/
def g (t : ℝ) := 4 * Y t ^ 2 * S 2 (Y t) - 6 * Y t * S 1 (Y t)

lemma df (t : ℝ) : HasDerivAt f (fp t) t := by
  convert! (dS 0 (Y_pos t)).comp t (dY t) using 1
  unfold fp
  ring

lemma dfp (t : ℝ) : HasDerivAt fp (g t - fp t) t := by
  convert! (((dY t).const_mul 2).mul ((dS 1 (Y_pos t)).comp t (dY t))).neg using 1
  simp only [fp, g, Function.comp_apply, Nat.reduceAdd]
  ring

lemma smooth_g : ContDiff ℝ ∞ g :=
  have sY : ContDiff ℝ ∞ Y := by unfold Y; fun_prop
  ((contDiff_const.mul (sY.pow 2)).mul (smooth 2)).sub ((contDiff_const.mul sY).mul (smooth 1))

section
open HurwitzZeta

lemma kernel (t : ℝ) : evenKernel 0 (exp (2*t)) = 1 + 2 * f t := by
  rw [evenKernel_eq_cosKernel_of_zero, add_comm, ← sub_eq_iff_eq_add]
  have h := hasSum_nat_cosKernel₀ 0 (exp_pos (2*t))
  simp at h
  exact h.unique (((sumS 0 (Y_pos t)).mul_left 2).congr_fun fun j => by
    rw [Y, m, pow_zero, one_mul]; ring_nf)

lemma reflect (t : ℝ) : 1/2 + f t = exp (-t) * (1/2 + f (-t)) := by
  have h := evenKernel_functional_equation 0 (exp (2*t))
  rw [← evenKernel_eq_cosKernel_of_zero, ← exp_mul, show 2*t*(1/2) = t by ring,
    one_div, one_div, ← exp_neg, ← exp_neg, ← mul_neg, kernel, kernel] at h
  linear_combination h/2

private lemma reflect_p (t : ℝ) :
    1/2 + f t + fp t = -(exp (-t) * fp (-t)) := by
  have h := (df t).const_add (1/2)
  rw [funext reflect] at h
  have h' := h.unique (((hasDerivAt_id' t).neg.exp).mul
    (((df (-t)).comp t (hasDerivAt_id' t).neg).const_add (1/2)))
  rw [reflect]
  linear_combination h'

lemma reflect_g (t : ℝ) : g t = exp (-t) * g (-t) := by
  have h := ((df t).const_add (1/2)).add (dfp t)
  change HasDerivAt (fun x => 1/2 + f x + fp x) _ _ at h
  rw [funext reflect_p] at h
  have h' := h.unique ((((hasDerivAt_id' t).neg.exp).mul
    ((dfp (-t)).comp t (hasDerivAt_id' t).neg)).neg)
  dsimp only [Function.comp_apply] at h'
  linear_combination h'

end

lemma series_g (t : ℝ) :
    HasSum (fun j => (4 * (m j * Y t)^2 - 6 * (m j * Y t)) * exp (-(m j * Y t))) (g t) :=
  ((((sumS 2 (Y_pos t)).mul_left _).sub
    ((sumS 1 (Y_pos t)).mul_left _)).congr_fun fun _ => by ring)

lemma pos_g (t : ℝ) : 0 < g t := by
  suffices h : ∀ t, 0 ≤ t → 0 < g t from (le_total 0 t).elim (h t) fun ht => by
    rw [reflect_g]; exact mul_pos (exp_pos _) (h _ (neg_nonneg.mpr ht))
  intro x hx
  have p (j) : 0 < (4 * (m j * Y x)^2 - 6 * (m j * Y x)) * exp (-(m j * Y x)) := by
    have : 3 < m j * Y x := pi_gt_three.trans_le ((Y_lower hx).trans
      (le_mul_of_one_le_left (Y_pos x).le (one_le_m j)))
    exact mul_pos (by nlinarith) (exp_pos _)
  rw [← (series_g x).tsum_eq]
  exact (series_g x).summable.tsum_pos (fun j => (p j).le) 0 (p 0)

/-- The first derivative costs a bounded shift in the theta kernel.
Used only for integration by parts before continuation. -/
lemma fp_le (t : ℝ) : |fp t| ≤ 4 * f (t-1) := by
  have hS : 0 ≤ S 1 (Y t) := tsum_nonneg fun j => by unfold m; positivity
  have sh : Y (t-1) ≤ Y t / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ ≤ Y (t-1) * exp 2 := by
        gcongr; exact (Y_pos _).le; linarith [add_one_le_exp 2]
      _ = _ := by rw [Y, Y, mul_assoc, ← exp_add]; ring_nf
  rw [fp, abs_neg, abs_of_nonneg (by have := Y_pos t; positivity)]
  refine hasSum_le (fun j => ?_) ((sumS 1 (Y_pos t)).mul_left _)
    ((sumS 0 (Y_pos (t-1))).mul_left _)
  rw [pow_one, pow_zero, one_mul, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show _ ≤ 4 * exp (m j * Y t/2) by linarith [add_one_le_exp (m j * Y t/2)]) (exp_pos _).le) ?_
  rw [mul_assoc, ← exp_add]
  have := mul_le_mul_of_nonneg_left sh (zero_le_one.trans (one_le_m j))
  gcongr; linarith

/-! ## Decay to all orders -/

lemma S_le (k : ℕ) (hy : 1 ≤ y) :
    ‖S k y‖ ≤ (exp 1 * S k 1) * exp (-y) := by
  rw [Real.norm_of_nonneg (show 0 ≤ S k y from tsum_nonneg fun j => by unfold m; positivity),
    mul_right_comm, ← exp_add]
  refine hasSum_le (fun j => ?_) (sumS k (by linarith))
    ((sumS k one_pos).mul_left _)
  rw [mul_left_comm, ← exp_add]
  have := one_le_m j
  have : 0 ≤ m j := zero_le_one.trans this
  gcongr; nlinarith

private def T (a : ℝ) (k : ℕ) (t : ℝ) := exp (a*t) * S k (Y t)

private lemma dT (a : ℝ) (k : ℕ) :
    deriv (T a k) = fun t => a * T a k t - 2*π * T (a+2) (k+1) t := by
  funext t
  apply HasDerivAt.deriv
  convert! (((hasDerivAt_id' t).const_mul a).exp.mul ((dS k (Y_pos t)).comp t (dY t))) using 1
  rw [T, T, add_mul, exp_add]
  dsimp only [Function.comp_apply, Y]
  ring

private def Cost (n : ℕ) (A : ℝ) (F : ℝ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ x → ‖iteratedDeriv n F x‖ ≤ C * exp (A*x - Y x)

private lemma cost_sub {n : ℕ} {A B : ℝ} {F G : ℝ → ℝ} (p q : ℝ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hf : Cost n A F) (hg : Cost n B G)
    {L} (ha : A ≤ L) (hb : B ≤ L) :
    Cost n L (fun t => p * F t - q * G t) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨‖p‖*C + ‖q‖*D, by positivity, fun x hx => ?_⟩
  have f' := (hF.of_le (show (n:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := x)
  have g' := (hG.of_le (show (n:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := x)
  rw [iteratedDeriv_fun_sub (contDiffAt_const.mul f') (contDiffAt_const.mul g'),
    iteratedDeriv_const_mul _ f', iteratedDeriv_const_mul _ g']
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
  gcongr
  · exact (hf x hx).trans (by gcongr)
  · exact (hg x hx).trans (by gcongr)

private lemma smooth_T (a : ℝ) (k : ℕ) : ContDiff ℝ ∞ (T a k) :=
  (contDiff_const.mul contDiff_id).exp.mul (smooth k)

private lemma cost_T (n : ℕ) (a : ℝ) (k : ℕ) : Cost n (a+2*n) (T a k) := by
  induction n generalizing a k with
  | zero =>
    have hs : 0 ≤ S k 1 := tsum_nonneg fun j => by unfold m; positivity
    refine ⟨exp 1 * S k 1, by positivity, fun x hx => ?_⟩
    rw [iteratedDeriv_zero, T, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Nat.cast_zero,
      mul_zero, add_zero, sub_eq_add_neg, exp_add, mul_left_comm _ (exp (a*x))]
    exact mul_le_mul_of_nonneg_left (S_le k (by linarith [Y_lower hx, pi_gt_three])) (exp_pos _).le
  | succ n ih =>
    suffices h : Cost n (a+2*↑(n+1)) (deriv (T a k)) from by
      simpa only [Cost, iteratedDeriv_succ']
    rw [dT]
    exact cost_sub _ _ (smooth_T ..) (smooth_T ..) (ih ..) (ih ..)
      (by push_cast; linarith) (by push_cast; linarith)

private lemma cost_g (n : ℕ) {a : ℝ} (ha : a ≤ 1) :
    Cost n (5+2*n) (fun t => exp (a*t) * g t) := by
  have e (t) : exp (a*t) * g t =
      4*π^2 * T (a+2+2) 2 t - 6*π * T (a+2) 1 t := by
    simp only [T, g, Y, add_mul, exp_add]
    ring
  rw [funext e]
  exact cost_sub _ _ (smooth_T ..) (smooth_T ..) (cost_T ..) (cost_T ..)
    (by linarith) (by linarith)

lemma decay (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ t,
      ‖iteratedDeriv k g t‖ ≤ C * exp ((5+2*n)*|t| - Y |t|) := by
  have h (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv k g t‖ ≤ C * exp ((5+2*k)*|t| - Y |t|) := by
    have hr : Cost k (5+2*k) g := by simpa using cost_g k (a := 0) (by norm_num)
    have hl : Cost k (5+2*k) (fun t => g (-t)) := by
      simpa only [show ∀ t, exp (1*t) * g t = g (-t) from fun t => by
        rw [reflect_g (-t), one_mul, neg_neg]] using cost_g k le_rfl
    obtain ⟨C, hC, h⟩ := hr
    obtain ⟨D, hD, h'⟩ := hl
    refine ⟨max C D, by positivity, fun t => ?_⟩
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
      exact (h _ ht).trans (by gcongr; exact le_max_left ..)
    · rw [abs_of_nonpos ht]
      refine le_trans ?_ (le_trans (h' _ (neg_nonneg.mpr ht))
        (by gcongr; exact le_max_right ..))
      simp [iteratedDeriv_comp_neg]
  choose C hC h using h
  obtain ⟨D, hD⟩ := ((Set.finite_Iic n).image C).bddAbove
  refine ⟨D, (hC n).trans (hD ⟨n, Set.self_mem_Iic, rfl⟩), fun k hk t => (h k t).trans ?_⟩
  exact mul_le_mul (hD ⟨k, hk, rfl⟩) (by gcongr) (exp_pos _).le
    ((hC n).trans (hD ⟨n, Set.self_mem_Iic, rfl⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
