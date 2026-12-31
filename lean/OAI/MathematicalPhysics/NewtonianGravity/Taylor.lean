module

public import OAI.MathematicalPhysics.NewtonianGravity.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interpolation and Taylor estimates

In arbitrary real normed spaces, all intermediate order derivatives at the
center of a ball are controlled by bounds for the function and one high
derivative on the ball (after natural scaling).
See `OAI.MathematicalPhysics.NewtonianGravity.Interpolation.deriv_le`. We prove this directly by the finite
difference trick, avoiding polarization.

Then we give Taylor's theorem for functions on real normed spaces, in Peano
form (`taylor_eq_iff`), with remainder (`norm_sub_taylor_le`), and
with differentiated remainders (`cscaled_sub_taylor_le`).
We also give translation estimates on the space of polynomials,
and directional derivative formulas.

These results use the coordinate-free Taylor polynomial of
`Polynomial`. Having shown there that its derivatives at 0 are the
expected ones, here we obtain estimates directly from a scaled
mean value estimate; and to get uniqueness in the Peano form we
use interpolation.
-/

public section
noncomputable section

/-! ## Interpolation of derivative bounds on balls -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Interpolation

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "D" => iteratedFDeriv ℝ

/-- Bounds on the closed ball of radius `n δ`. -/
private structure Bounds (n : ℕ) (δ M : ℝ) (f : E → F) (x : E) : Prop where
  pos : 0 < δ
  smooth : ∀ y ∈ closedBall x (n*δ), ContDiffAt ℝ n f y
  val : ∀ y ∈ closedBall x (n*δ), ‖f y‖ ≤ M
  top : ∀ y ∈ closedBall x (n*δ), ‖D n f y‖ ≤ M / δ^n

variable {n : ℕ} {δ M : ℝ} {f : E → F} {x y z : E}

private lemma step_eq (M δ : ℝ) (hp : 0 < δ) (n : ℕ) :
    M / δ^(n+1) * δ = M / δ^n := by
  rw [pow_succ, ← div_div, div_mul_cancel₀ _ hp.ne']

namespace Bounds

private lemma center (h : Bounds n δ M f x) : x ∈ closedBall x (n*δ) :=
  mem_closedBall_self (mul_nonneg (Nat.cast_nonneg _) h.pos.le)

private lemma nonneg (h : Bounds n δ M f x) : 0 ≤ M :=
  le_trans (norm_nonneg _) (h.val x h.center)

private lemma smooth_lower (h : Bounds n δ M f x) {j : ℕ} (hj : j ≤ n)
    (hy : y ∈ closedBall x (n*δ)) : ContDiffAt ℝ j f y :=
  (h.smooth _ hy).of_le (Nat.cast_le.mpr hj)

private lemma grow (h : Bounds (n+1) δ M f x) :
    closedBall x (n*δ) ⊆ closedBall x (↑(n+1)*δ) :=
  closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_succ n)) h.pos.le)

private lemma lip (h : Bounds (n+1) δ M f x) {r : ℝ}
    (hy : y ∈ closedBall x (↑(n+1)*δ)) (hz : z ∈ closedBall x (↑(n+1)*δ))
    (hd : ‖y - z‖ ≤ r) :
    ‖D n f y - D n f z‖ ≤ M / δ^(n+1) * r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd
    (div_nonneg h.nonneg (pow_nonneg h.pos.le _)))
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun _ ha => (h.smooth _ ha).differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
    (fun _ ha => norm_fderiv_iteratedFDeriv.trans_le (h.top _ ha)) hz hy

/-- The key inductive step. Top derivative order goes down
by one because a finite difference gains a step size. -/
private lemma diff (h : Bounds (n+1) δ M f x) (v : E) (hv : ‖v‖ ≤ δ) :
    ∃ g, Bounds n δ (2*M) g x ∧
      ∀ j ≤ n, D j g x = D j f (x + v) - D j f x := by
  let g := (fun y => f (y + v)) - f
  have grows (y : E) (hy : y ∈ closedBall x (n*δ)) :
      y + v ∈ closedBall x (↑(n+1)*δ) := by
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * δ)]
    exact (dist_triangle _ y x).trans
      (add_le_add (by rwa [dist_eq_norm, add_sub_cancel_left]) hy)
  have left (y : E) (hy : y ∈ closedBall x (n*δ)) :
      ContDiffAt ℝ n (fun y => f (y + v)) y :=
    (h.smooth_lower (Nat.le_succ _) (grows y hy)).comp y (contDiffAt_id.add contDiffAt_const)
  have right (y : E) (hy : y ∈ closedBall x (n*δ)) : ContDiffAt ℝ n f y :=
    h.smooth_lower (Nat.le_succ _) (h.grow hy)
  have eqn (y : E) (hy : y ∈ closedBall x (n*δ)) (j : ℕ) (hj : j ≤ n) :
      D j g y = D j f (y + v) - D j f y := by
    dsimp only [g]
    rw [iteratedFDeriv_sub_apply ((left _ hy).of_le (Nat.cast_le.mpr hj))
      ((right _ hy).of_le (Nat.cast_le.mpr hj)), iteratedFDeriv_comp_add_right]
  refine ⟨g, ⟨h.pos, fun y hy => (left y hy).sub (right y hy), ?_, ?_⟩,
    eqn _ (mem_closedBall_self (mul_nonneg (Nat.cast_nonneg _) h.pos.le))⟩
  · intro y hy
    exact (norm_sub_le ..).trans ((add_le_add
      (h.val _ (grows y hy)) (h.val _ (h.grow hy))).trans_eq (two_mul _).symm)
  · intro y hy
    rw [eqn _ hy _ le_rfl]
    apply (h.lip (grows y hy) (h.grow hy) (by rwa [add_sub_cancel_left] : ‖y+v-y‖ ≤ δ)).trans
    rw [step_eq _ _ h.pos]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left h.nonneg one_le_two) (pow_nonneg h.pos.le _)

/-- Control the derivative by its variation and a difference estimate. -/
private lemma secant {a b : ℝ} (hp : 0 < δ)
    (hd : ∀ y ∈ closedBall x δ, DifferentiableAt ℝ f y)
    (hv : ∀ y ∈ closedBall x δ, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ a)
    (hs : ∀ v : E, ‖v‖ ≤ δ → ‖f (x + v) - f x‖ ≤ b) :
    ‖fderiv ℝ f x‖ ≤ (a*δ + b)/δ := by
  have hx := mem_closedBall_self (x := x) hp.le
  have ha := (norm_nonneg _).trans (hv x hx)
  have hb := (norm_nonneg _).trans (hs 0 (norm_zero.trans_le hp.le))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
    (div_nonneg (add_nonneg (mul_nonneg ha hp.le) hb) hp.le)
  intro u hu
  have hn : ‖δ • u‖ = δ := by rw [norm_smul, Real.norm_of_nonneg hp.le, hu, mul_one]
  have hy : x + δ • u ∈ closedBall x δ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn]
  have hr := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le' hd hv hx hy
  rw [add_sub_cancel_left, hn, norm_sub_rev] at hr
  have h := (norm_le_norm_sub_add ..).trans (add_le_add hr (hs _ hn.le))
  rw [le_div_iff₀ hp, mul_comm]
  rwa [map_smul, norm_smul, Real.norm_of_nonneg hp.le] at h

private def loss : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + loss n * 2

private lemma loss_ge (n : ℕ) : 1 ≤ loss n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans ih) zero_le_two)

/-- Estimate the penultimate derivative at the center. -/
private lemma penultimate (h : Bounds (n+1) δ M f x) :
    ‖D n f x‖ ≤ loss n * M / δ^n := by
  induction n generalizing M f with
  | zero =>
    rw [norm_iteratedFDeriv_zero, loss, one_mul, pow_zero, div_one]
    exact h.val x h.center
  | succ n ih =>
    have inc : closedBall x δ ⊆ closedBall x (↑(n+2)*δ) :=
      closedBall_subset_closedBall (le_mul_of_one_le_left h.pos.le
        (Nat.one_le_cast.mpr (Nat.succ_pos _)))
    rw [← norm_fderiv_iteratedFDeriv]
    refine (secant (a := M / δ^(n+1)) (b := loss n * (2*M) / δ^n) h.pos ?_ ?_ ?_).trans_eq ?_
    · intro y hy
      exact (h.smooth y (inc hy)).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos 1)))
    · intro y hy
      rw [fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply,
        ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
      have hd : ‖y - x‖ ≤ δ := by rwa [← dist_eq_norm]
      exact (h.lip (inc hy) h.center hd).trans_eq (step_eq _ _ h.pos _)
    · intro v hv
      obtain ⟨g,hg,eqn⟩ := h.diff v hv
      rw [← eqn n (Nat.le_succ _)]
      exact ih hg
    · rw [step_eq _ _ h.pos, ← add_div, div_div, ← pow_succ,
        loss, add_mul, one_mul, mul_assoc]

private lemma lower (h : Bounds (n+1) δ M f x) :
    Bounds n δ ((n + loss n)*M) f x where
  pos := h.pos
  smooth _ hy := h.smooth_lower (Nat.le_succ _) (h.grow hy)
  val _ hy := (h.val _ (h.grow hy)).trans (le_mul_of_one_le_left h.nonneg
    ((loss_ge n).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  top y hy := by
    have hd : ‖y - x‖ ≤ n*δ := by rwa [← dist_eq_norm]
    refine (norm_le_norm_sub_add _ (D n f x)).trans ((add_le_add
      (h.lip (h.grow hy) h.center hd) h.penultimate).trans_eq ?_)
    rw [mul_left_comm (_ / _), step_eq _ _ h.pos, add_mul,
      ← mul_div_assoc, ← add_div]

private def cost : ℕ → ℝ
  | 0 => 1
  | n+1 => cost n * (n + loss n)

private lemma cost_ge (n : ℕ) : 1 ≤ cost n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact one_le_mul_of_one_le_of_one_le ih
      ((loss_ge n).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))

private lemma all (h : Bounds n δ M f x) {j : ℕ} (hj : j ≤ n) :
    ‖D j f x‖ ≤ cost n * M / δ^j := by
  induction n generalizing M with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [cost, one_mul]
    exact h.top x h.center
  | succ n ih =>
    rcases hj.eq_or_lt with rfl | hlt
    · exact (h.top x h.center).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left h.nonneg (cost_ge _)) (pow_nonneg h.pos.le _))
    · rw [cost, mul_assoc]
      exact ih h.lower (Nat.le_of_lt_succ hlt)

end Bounds

/-- A constant depending only on the number of derivatives. -/
def cost (n : ℕ) := (n+1:ℝ)^n * Bounds.cost n

lemma one_le_cost (n : ℕ) : 1 ≤ cost n :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) (Bounds.cost_ge n)

/-- Interpolate a jet at the center of a ball. Only the zeroth and
highest derivatives need to be estimated on the ball. -/
theorem deriv_le {r : ℝ} (hr : 0 < r)
    (hf : ∀ y ∈ closedBall x r, ContDiffAt ℝ n f y)
    (hv : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    (hn : ∀ y ∈ closedBall x r, ‖D n f y‖ * r^n ≤ M)
    {j : ℕ} (hj : j ≤ n) :
    ‖D j f x‖ * r^j ≤ cost n * M := by
  have hs : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  let d := r / (n+1:ℝ)
  have dp : 0 < d := div_pos hr (zero_lt_one.trans_le hs)
  have dr : d * (n+1:ℝ) = r := div_mul_cancel₀ _ (zero_lt_one.trans_le hs).ne'
  have dsmall : d ≤ r := (le_mul_of_one_le_right dp.le hs).trans_eq dr
  have inc : closedBall x (n*d) ⊆ closedBall x r :=
    closedBall_subset_closedBall ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq
      ((mul_comm _ _).trans dr))
  have h : Bounds n d M f x :=
    ⟨dp, fun y hy => hf y (inc hy), fun y hy => hv y (inc hy),
     fun y hy => (le_div_iff₀ (pow_pos dp n)).mpr
       ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le dsmall n)
         (norm_nonneg _)).trans (hn y (inc hy)))⟩
  have hb := (le_div_iff₀ (pow_pos dp j)).mp (h.all hj)
  rw [← dr, mul_pow, ← mul_assoc, cost, mul_assoc _ (Bounds.cost n), mul_comm ((n+1:ℝ)^n)]
  exact mul_le_mul hb (pow_le_pow_right₀ hs hj)
    (pow_nonneg (zero_le_one.trans hs) _) (mul_nonneg
      (zero_le_one.trans (Bounds.cost_ge _)) h.nonneg)

end OAI.MathematicalPhysics.NewtonianGravity.Interpolation

/-! ## Taylor estimates -/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter
open scoped Topology FastNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {f : E → F} {x v y : E} {r M : ℝ}

local notation "J" => iteratedFDeriv ℝ

private theorem value_bound (h : CScaled k r f x M) : ‖f x‖ ≤ M := by
  simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using h.bound 0 (Nat.zero_le _)

private theorem scaled_one : CScaled k 1 f x M ↔ CBound k f x M := by
  constructor
  · rintro ⟨hc, hb⟩
    exact ⟨hc, by simpa only [abs_one, one_pow, mul_one] using hb⟩
  · rintro ⟨hc, hb⟩
    exact ⟨hc, by simpa only [abs_one, one_pow, mul_one] using hb⟩

/-! ### Estimates for polynomials -/

theorem CScaled.taylor_le (h : CScaled k r f x M) :
    CScaled k r (taylor k f x) 0 M := by
  refine ⟨(contDiff_taylor ..).contDiffAt, fun i hi => ?_⟩
  rw [iteratedFDeriv_taylor h.contDiffAt hi]
  exact h.bound i hi

theorem CBound.taylor_le (h : CBound k f x M) :
    CBound k (taylor k f x) 0 M := scaled_one.mp ((scaled_one.mpr h).taylor_le)

theorem IsPoly.cScaled_any (h : IsPoly k f) (hb : CScaled k r f x M) (l : ℕ) :
    CScaled l r f x M := by
  refine ⟨h.contDiff.contDiffAt, fun i _ => ?_⟩
  rcases le_or_gt i k with hi | hi
  · exact hb.bound i hi
  rw [h.vanishes_of_lt hi, norm_zero, zero_mul]
  exact (norm_nonneg _).trans (value_bound hb)

theorem IsPoly.cBound_any (h : IsPoly k f) (hb : CBound k f x M) (l : ℕ) :
    CBound l f x M :=
  scaled_one.mp (h.cScaled_any (scaled_one.mpr hb) _)

theorem IsPoly.cScaled_shift (h : IsPoly k f) (hb : CScaled k r f x M)
    (hy : ‖y - x‖ ≤ r) (l : ℕ) :
    CScaled l r f y ((k + 1) * M) := by
  have hr := (norm_nonneg _).trans hy
  have hm := (norm_nonneg _).trans (value_bound hb)
  have ht : CScaled (k + 1) r f y (0 + ↑(k + 1) * M) :=
    cscaled_of_highest hy hm
      (fun _ _ => h.contDiff.contDiffAt)
      (fun i hi => by
        simpa only [abs_of_nonneg hr] using hb.bound i (Nat.le_of_lt_succ hi))
      (fun _ _ => by rw [h.vanishes, norm_zero, zero_mul])
  rw [zero_add, Nat.cast_succ] at ht
  exact (h.mono (Nat.le_succ k)).cScaled_any ht l

theorem IsPoly.cBound_shift (h : IsPoly k f) (hb : CBound k f x M)
    (hy : ‖y - x‖ ≤ 1) (l : ℕ) :
    CBound l f y ((k + 1) * M) :=
  scaled_one.mp (h.cScaled_shift (scaled_one.mpr hb) hy _)

/-! ### Remainder estimates -/

private theorem rem_diff (j : ℕ) (hf : ContDiffAt ℝ k f (x + v)) :
    ContDiffAt ℝ k (fun w => f (x + w) - taylor j f x w) v :=
  (hf.comp v (contDiffAt_const.add contDiffAt_id)).sub (contDiff_taylor ..).contDiffAt

private theorem rem_iterated (j : ℕ) (hf : ContDiffAt ℝ k f (x + v)) :
    J k (fun w => f (x + w) - taylor j f x w) v =
      J k f (x + v) - J k (taylor j f x) v := by
  have hc : ContDiffAt ℝ k (fun w => f (x + w)) v :=
    hf.comp v (contDiffAt_const.add contDiffAt_id)
  change J k ((fun w => f (x + w)) - taylor j f x) v = _
  rw [iteratedFDeriv_sub_apply hc (contDiff_taylor ..).contDiffAt,
    iteratedFDeriv_comp_add_left]

private theorem rem_flat (hf : ContDiffAt ℝ k f x) {i} (hi : i ≤ k) :
    J i (fun w => f (x + w) - taylor k f x w) 0 = 0 := by
  have hc : ContDiffAt ℝ i f (x + 0) := by
    rw [add_zero]
    exact hf.of_le (Nat.cast_le.mpr hi)
  rw [rem_iterated k hc, add_zero, iteratedFDeriv_taylor hf hi, sub_self]

theorem cbound_sub_taylor_zero (hf : ContDiffAt ℝ k f x) :
    CBound k (fun v => f (x + v) - taylor k f x v) 0 0 :=
  ⟨rem_diff k (by rwa [add_zero]), fun i hi => by rw [rem_flat hf hi, norm_zero]⟩

private theorem rem_high {j : ℕ} (hj : j < k) (hf : ContDiffAt ℝ k f (x + v)) :
    J k (fun w => f (x + w) - taylor j f x w) v = J k f (x + v) := by
  rw [rem_iterated j hf, (taylor_isPoly ..).vanishes_of_lt hj, sub_zero]

private theorem seg {z : E} (hz : z ∈ segment ℝ 0 v) : x + z ∈ segment ℝ x (x + v) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [smul_zero, zero_add, smul_add, ← add_assoc, ← add_smul, hab, one_smul]

/-- Truncate after order j. Bounds on the higher derivatives, through k,
give bounds on the remainder through the same order. -/
theorem cscaled_sub_taylor {j} (hj : j < k) (hv : ‖v‖ ≤ r)
    (hc : ∀ y ∈ segment ℝ x (x + v), ContDiffAt ℝ k f y)
    (ht : ∀ y ∈ segment ℝ x (x + v), ∀ i, j < i → i ≤ k → ‖J i f y‖ * r ^ i ≤ M) :
    CScaled k r (fun w => f (x + w) - taylor j f x w) v M := by
  have hr := (norm_nonneg _).trans hv
  let g := fun w => f (x + w) - taylor j f x w
  have high (z) (hz : z ∈ segment ℝ 0 v) (i) (hi : j < i) (hik : i ≤ k) :
      ‖J i g z‖ * r ^ i ≤ M := by
    dsimp only [g]
    rw [rem_high hi ((hc _ (seg hz)).of_le (Nat.cast_le.mpr hik))]
    exact ht _ (seg hz) i hi hik
  have hs : CScaled (j + 1) r g v M := by
    refine cscaled_of_flat (x := 0) (by rwa [sub_zero]) ?_ ?_ ?_
    · exact fun z hz => rem_diff _ ((hc _ (seg hz)).of_le (Nat.cast_le.mpr hj))
    · have hx := hc x (left_mem_segment ..)
      exact fun i hi => rem_flat (hx.of_le (Nat.cast_le.mpr hj.le)) (Nat.le_of_lt_succ hi)
    · exact fun z hz => high z hz _ (Nat.lt_succ_self j) hj
  refine ⟨rem_diff j (hc _ (right_mem_segment ..)), fun i hik => ?_⟩
  rcases le_or_gt i j with hi | hi
  · exact hs.bound i (Nat.le_succ_of_le hi)
  · rw [abs_of_nonneg hr]
    exact high v (right_mem_segment ..) i hi hik

theorem norm_sub_taylor_le
    (hc : ∀ y ∈ segment ℝ x (x + v), ContDiffAt ℝ ↑(k + 1) f y)
    (ht : ∀ y ∈ segment ℝ x (x + v), ‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ M) :
    ‖f (x + v) - taylor k f x v‖ ≤ M * ‖v‖ ^ (k + 1) := by
  refine value_bound (f := fun w => f (x + w) - taylor k f x w)
    (cscaled_sub_taylor (Nat.lt_succ_self k) le_rfl hc ?_)
  intro y hy i hi hik
  obtain rfl : i = k + 1 := le_antisymm hik hi
  exact mul_le_mul_of_nonneg_right (ht y hy) (pow_nonneg (norm_nonneg _) _)

theorem cscaled_sub_taylor_le {j} (hj : j < k)
    (hv : ‖v‖ ≤ r) (hr : r ≤ 1)
    (h : ∀ y ∈ segment ℝ x (x + v), CBound k f y M) :
    CScaled k r (fun w => f (x + w) - taylor j f x w) v (M * r ^ (j + 1)) := by
  refine cscaled_sub_taylor hj hv (fun y hy => (h y hy).contDiffAt) ?_
  intro y hy i hi hik
  have hp := (norm_nonneg _).trans hv
  have hb := (h y hy).bound i hik
  exact mul_le_mul hb (pow_le_pow_of_le_one hp hr hi)
    (pow_nonneg hp i) ((norm_nonneg _).trans hb)

/-! ### Peano form -/

open Metric

theorem littleO_of_flat (hf : ContDiffAt ℝ k f x)
    (h : ∀ i ≤ k, J i f x = 0) :
    f =o[𝓝 x] (fun y => ‖y - x‖ ^ k) := by
  refine Asymptotics.isLittleO_iff.mpr (fun c hc => ?_)
  have hm : ∀ᶠ z in 𝓝 x, ‖J k f z‖ < c :=
    (hf.continuousAt_iteratedFDeriv le_rfl).norm.eventually
      (gt_mem_nhds (by dsimp only; rwa [h k le_rfl, norm_zero]))
  have hs := hf.eventually (fun e => ENat.natCast_ne_top _ (WithTop.coe_eq_coe.mp e))
  obtain ⟨r, hr, hh⟩ := nhds_basis_closedBall.eventually_iff.mp (hs.and hm)
  refine nhds_basis_closedBall.eventually_iff.mpr ⟨r, hr, fun y hy => ?_⟩
  have hseg := (convex_closedBall x r).segment_subset (mem_closedBall_self hr.le) hy
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact value_bound (cscaled_of_flat (x := x) le_rfl
    (fun z hz => (hh (hseg hz)).1)
    (fun i hi => h i hi.le)
    (fun z hz => mul_le_mul_of_nonneg_right (hh (hseg hz)).2.le (pow_nonneg (norm_nonneg _) _)))

theorem taylor_isLittleO (hf : ContDiffAt ℝ k f x) :
    (fun v => f (x + v) - taylor k f x v) =o[𝓝 0] (fun v => ‖v‖ ^ k) := by
  have hc := (cbound_sub_taylor_zero hf).contDiffAt
  simpa only [sub_zero] using littleO_of_flat hc (fun _ hi => rem_flat hf hi)

open Interpolation

theorem IsPoly.zero_of_littleO (hp : IsPoly k f)
    (h : f =o[𝓝 0] (fun v => ‖v‖ ^ k)) :
    f = 0 := by
  refine hp.ext (x := 0) IsPoly.zero (fun j hj => ?_)
  change J j f 0 = J j (fun _ => 0) 0
  rw [iteratedFDeriv_fun_zero, Pi.zero_apply, ← norm_le_zero_iff]
  refine le_of_forall_gt_imp_ge_of_dense (fun ε hε => ?_)
  let c := ε / cost (k + 1)
  have hpos := zero_lt_one.trans_le (one_le_cost (k + 1))
  have hc := div_pos hε hpos
  obtain ⟨r, hr, hh⟩ := nhds_basis_closedBall.eventually_iff.mp (h.bound hc)
  let s := min r 1
  have hs : 0 < s := lt_min hr zero_lt_one
  have hi : ‖J j f 0‖ * s ^ j ≤ cost (k + 1) * (c * s ^ k) := by
    refine deriv_le hs (fun _ _ => hp.contDiff.contDiffAt) ?_ ?_ (Nat.le_succ_of_le hj)
    · intro y hy
      refine (hh (closedBall_subset_closedBall (min_le_left ..) hy)).trans ?_
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hy) _) hc.le
    · intro y _
      rw [hp.vanishes, norm_zero, zero_mul]
      exact mul_nonneg hc.le (pow_nonneg hs.le _)
  rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne'] at hi
  exact le_of_mul_le_mul_right
    (hi.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hs.le (min_le_right ..) hj) hε.le))
    (pow_pos hs j)

theorem taylor_eq_iff (hf : ContDiffAt ℝ k f x) {p} (hp : IsPoly k p) :
    taylor k f x = p ↔ (fun v => f (x + v) - p v) =o[𝓝 0] (fun v => ‖v‖ ^ k) := by
  refine ⟨fun he => he ▸ taylor_isLittleO hf, fun h => ?_⟩
  refine sub_eq_zero.mp (((taylor_isPoly k f x).sub hp).zero_of_littleO ?_)
  exact (h.sub (taylor_isLittleO hf)).congr (fun _ => sub_sub_sub_cancel_left ..) (fun _ => rfl)

/-! ### Directional formulas -/

local notation "D" => fderiv ℝ

theorem hom_succ_dir (hf : ContDiffAt ℝ ↑(k + 1) f x) (v : E) :
    hom (k + 1) f x v =
      (k + 1 : ℝ)⁻¹ • hom k (fun y => D f y v) x v := by
  rw [hom_succ]
  exact congrArg ((k + 1 : ℝ)⁻¹ • ·)
    (hom_clm (ContinuousLinearMap.apply ℝ F v)
      (hf.fderiv_right (Nat.cast_succ k).ge) v).symm

theorem hom_two_dir (hf : ContDiffAt ℝ 2 f x) (v : E) :
    hom 2 f x v = (2 : ℝ)⁻¹ • D (fun y => D f y v) x v := by
  have h : ContDiffAt ℝ ↑(1 + 1) f x := hf
  rw [hom_succ_dir h, hom_one, Nat.cast_one, one_add_one_eq_two]

theorem hom_three_dir (hf : ContDiffAt ℝ 3 f x) (v : E) :
    hom 3 f x v =
      (6 : ℝ)⁻¹ • D (fun z => D (fun y => D f y v) z v) x v := by
  have h : ContDiffAt ℝ ↑(2 + 1) f x := hf
  have hd : ContDiffAt ℝ 2 (fun y => D f y v) x :=
    ((ContinuousLinearMap.apply ℝ F v).contDiff.contDiffAt).comp x
      (h.fderiv_right (Nat.cast_succ 2).ge)
  rw [hom_succ_dir h, hom_two_dir hd, smul_smul, ← mul_inv]
  norm_num

theorem taylor_two (hf : ContDiffAt ℝ 2 f x) (t : ℝ) (v : E) :
    taylor 2 f x (t • v) =
      f x + t • D f x v + (t ^ 2 / 2) • D (fun y => D f y v) x v := by
  rw [taylor_succ, taylor_one, map_smul, (hom_isHom ..).map_smul, hom_two_dir hf,
    smul_smul, div_eq_mul_inv]

theorem taylor_three (hf : ContDiffAt ℝ 3 f x) (t : ℝ) (v : E) :
    taylor 3 f x (t • v) =
      f x + t • D f x v + (t ^ 2 / 2) • D (fun y => D f y v) x v +
      (t ^ 3 / 6) • D (fun z => D (fun y => D f y v) z v) x v := by
  have hf' : ContDiffAt ℝ 2 f x := hf.of_le (Nat.cast_le.mpr (Nat.le_succ 2))
  rw [taylor_succ, taylor_two hf', (hom_isHom ..).map_smul, hom_three_dir hf,
    smul_smul, ← div_eq_mul_inv]

end OAI.MathematicalPhysics.NewtonianGravity
