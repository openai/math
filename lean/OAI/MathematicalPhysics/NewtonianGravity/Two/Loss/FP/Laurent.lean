module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Real Filter Topology
open scoped ContDiff

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP

/-- Polynomial (coefficients low degree first). -/
inductive Poly
  | nil
  | cons (a : ℚ) (p : Poly)

namespace Poly

def C (a : ℚ) := cons a nil

def X := cons 0 (C 1)

def scale (a : ℚ) : Poly → Poly
  | nil => nil
  | cons b p => cons (a * b) (scale a p)

def add : Poly → Poly → Poly
  | nil => id
  | cons a p => fun
    | nil => cons a p
    | cons b q => cons (a + b) (add p q)

instance : Add Poly := ⟨add⟩
instance : Neg Poly := ⟨scale (-1)⟩
instance : Sub Poly := ⟨fun p q => p + -q⟩

def mul : Poly → Poly → Poly
  | nil, _ => nil
  | cons a p, q => scale a q + cons 0 (mul p q)

instance : Mul Poly := ⟨mul⟩

def pow (p : Poly) : ℕ → Poly
  | 0 => C 1
  | n + 1 => pow p n * p

instance : Pow Poly ℕ := ⟨pow⟩

def check : Poly → ℚ → ℚ
  | nil, _ => 0
  | cons a p, x => a + x * check p x

noncomputable def eval : Poly → ℝ → ℝ
  | nil, _ => 0
  | cons a p, x => a + x * eval p x

section
variable (p q : Poly) (a : ℚ) (x : ℝ)

lemma eval_cons : (cons a p).eval x = a + x * p.eval x := rfl

lemma eval_C : (C a).eval x = a := by simp [C, eval]

lemma eval_X : X.eval x = x := by simp [X, eval_cons, eval_C]

lemma eval_scale : (scale a p).eval x = a * p.eval x := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons _ _ ih =>
    rw [scale, eval_cons, eval_cons, ih, Rat.cast_mul]
    est

lemma eval_neg : (-p).eval x = -p.eval x := by
  change (scale (-1) p).eval x = _
  rw [eval_scale, Rat.cast_neg, Rat.cast_one, neg_one_mul]

lemma eval_add : (p + q).eval x = p.eval x + q.eval x := by
  induction p generalizing q with
  | nil => exact (zero_add _).symm
  | cons a p ih =>
    cases q with
    | nil => exact (add_zero _).symm
    | cons b q =>
      change (cons (a + b) (p + q)).eval x = _
      rw [eval_cons, eval_cons, eval_cons, ih, Rat.cast_add]
      est

lemma eval_sub : (p - q).eval x = p.eval x - q.eval x := by
  change (p + -q).eval x = _
  rw [eval_add, eval_neg, sub_eq_add_neg]

lemma eval_mul : (p * q).eval x = p.eval x * q.eval x := by
  induction p with
  | nil => exact (zero_mul _).symm
  | cons a p ih =>
    change (scale a q + cons 0 (p * q)).eval x = _
    rw [eval_add, eval_scale, eval_cons, eval_cons, ih, Rat.cast_zero]
    est

lemma eval_pow (n : ℕ) : (p ^ n).eval x = p.eval x ^ n := by
  induction n with
  | zero =>
    change (C 1).eval x = _
    rw [eval_C, Rat.cast_one, pow_zero]
  | succ n ih =>
    change (p ^ n * p).eval x = _
    rw [eval_mul, ih, pow_succ]

lemma check_eq : (p.check a : ℝ) = p.eval a := by
  induction p with
  | nil => exact Rat.cast_zero
  | cons _ _ ih => rw [check, eval_cons, Rat.cast_add, Rat.cast_mul, ih]

lemma smooth {n : ℕ∞ω} : ContDiff ℝ n p.eval := by
  induction p with
  | nil => exact contDiff_const
  | cons => exact contDiff_const.add (contDiff_id.mul ‹_›)

lemma continuous : Continuous p.eval := (p.smooth (n := 1)).continuous
end

/-! ## Vanishing order -/

def flat : ℕ → Poly → Bool
  | 0, _ => true
  | _ + 1, nil => true
  | n + 1, cons a p => decide (a = 0) && flat n p

variable {p : Poly} {n d : ℕ}

lemma of_flat (h : flat n p) :
    ∃ q : Poly, ∀ x, p.eval x = x ^ n * q.eval x := by
  induction n generalizing p with
  | zero => exact ⟨p, fun x => by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    cases p with
    | nil => exact ⟨nil, fun _ => (mul_zero _).symm⟩
    | cons a p =>
      rw [flat, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hp⟩ := h
      obtain ⟨q, hq⟩ := ih hp
      exact ⟨q, fun x => by rw [eval_cons, Rat.cast_zero, zero_add, hq, pow_succ', mul_assoc]⟩

lemma flat_tendsto (h : flat n p) (hd : d < 2 * n) :
    Tendsto (fun x => p.eval (x ^ 2) / x ^ d) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨q, hq⟩ := of_flat h
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (hi.pow (2 * n - d)).mul ((q.continuous.tendsto _).comp (hi.pow 2))
  rw [zero_pow (Nat.sub_pos_of_lt hd).ne', zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  rw [hq, pow_sub₀ x hx.ne' hd.le, pow_mul, div_eq_mul_inv, mul_right_comm]
  rfl

/-! ## Laurent operations -/

/-- Euler derivative on x^j p(x²), acting at base exponent j. -/
def tilt : ℤ → Poly → Poly
  | _, nil => nil
  | j, cons a p => cons (a * j) (tilt (j + 2) p)

def untilt : ℤ → Poly → Poly
  | _, nil => nil
  | j, cons a p => cons (a / j) (untilt (j + 2) p)

lemma tilt_untilt {j : ℤ} (hj : 0 < j ∨ Odd j) (p : Poly) : tilt j (untilt j p) = p := by
  induction p generalizing j with
  | nil => rfl
  | cons a p ih =>
    have hn : j ≠ 0 := hj.elim (·.ne') (by rintro ⟨_, _⟩; omega)
    have hj' : 0 < j + 2 ∨ Odd (j + 2) :=
      hj.imp (fun h => add_pos h zero_lt_two) (fun h => h.add_even even_two)
    rw [untilt, tilt, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hn), ih hj']

lemma hasDeriv_tilt (p : Poly) (j : ℤ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => x ^ j * p.eval (x ^ 2))
      (x ^ (j - 1) * (tilt j p).eval (x ^ 2)) x := by
  induction p generalizing j with
  | nil =>
    simp only [eval, tilt, mul_zero]
    exact hasDerivAt_const _ _
  | cons a p ih =>
    have h := ((hasDerivAt_zpow j x (.inl hx)).mul_const (a : ℝ)).add (ih (j + 2))
    rw [tilt, eval_cons]
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_ne_nhds hx] with y hy
      rw [Pi.add_apply, eval_cons, zpow_add₀ hy, mul_add, ← mul_assoc]
      rfl
    · rw [Rat.cast_mul, Rat.cast_intCast, show j + 2 - 1 = j - 1 + 2 by omega, zpow_add₀ hx]
      rw [show x ^ (2 : ℤ) = x ^ (2 : ℕ) by rfl]
      est

lemma hasDeriv_div (p : Poly) (d : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => p.eval (x ^ 2) / x ^ d)
      ((tilt (-(d : ℤ)) p).eval (x ^ 2) / x ^ (d + 1)) x := by
  have he : -(d : ℤ) - 1 = -(↑(d + 1 : ℕ)) := by omega
  simpa only [he, zpow_neg, zpow_natCast, div_eq_inv_mul] using
    p.hasDeriv_tilt (-d) hx

/-! ## Bernstein positivity -/

def allNonneg : Poly → Bool
  | nil => true
  | cons a p => decide (0 ≤ a) && allNonneg p

def length : Poly → ℕ
  | nil => 0
  | cons _ p => length p + 1

/-- (1+x)^n. -/
def binom : ℕ → Poly
  | 0 => C 1
  | n + 1 => let p := binom n; p + cons 0 p

/-- Bernstein transformation to test on [0,c]. -/
def mobius (c : ℚ) : Poly → Poly
  | nil => nil
  | cons a p => scale a (binom (p.length + 1)) + scale c (mobius c p)

def bern (c : ℚ) (p : Poly) := (mobius c p).allNonneg

private lemma nn {x : ℝ} (hx : 0 ≤ x) (hp : p.allNonneg) : 0 ≤ p.eval x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact add_nonneg (Rat.cast_nonneg.mpr hp.1) (mul_nonneg hx (ih hp.2))

private lemma eval_binom (n : ℕ) (x : ℝ) : (binom n).eval x = (1 + x) ^ n := by
  induction n with
  | zero => rw [binom, eval_C, Rat.cast_one, pow_zero]
  | succ n ih =>
    rw [binom, eval_add, eval_cons, ih, Rat.cast_zero, pow_succ]
    est

private lemma eval_mobius (p : Poly) {c : ℚ} {x y : ℝ} (h : (c : ℝ) = (1 + y) * x) :
    (mobius c p).eval y = (1 + y) ^ p.length * p.eval x := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons a p ih =>
    rw [mobius, length, eval_add, eval_scale, eval_scale, ih, h, eval_binom,
      eval_cons, pow_succ]
    est

lemma nonneg {c : ℚ} (h : bern c p) {x : ℝ} (hx : 0 < x) (hc : x ≤ c) :
    0 ≤ p.eval x := by
  have hy : 0 ≤ (c : ℝ) / x - 1 := by est [hx, hc]
  have he : (c : ℝ) = (1 + (c / x - 1)) * x := by est [hx]
  have hp := nn hy (p := mobius c p) h
  rw [eval_mobius _ he] at hp
  exact nonneg_of_mul_nonneg_right hp (pow_pos (by est [hy]) _)

end Poly

/-! ## Trigonometric Taylor bounds -/

noncomputable def k (x : ℝ) := 1 - cos x
noncomputable def s (x : ℝ) := x - sin x

lemma s_pos {x} (hx : 0 < x) : 0 < s x := sub_pos.mpr (sin_lt hx)

lemma hasDeriv_s (x : ℝ) : HasDerivAt s (k x) x :=
  (hasDerivAt_id x).sub (hasDerivAt_sin x)

lemma hasDeriv_k (x : ℝ) : HasDerivAt k (sin x) x :=
  ((hasDerivAt_cos x).const_sub 1).congr_deriv (neg_neg _)

lemma continuous_s : Continuous s := continuous_id.sub continuous_sin

lemma continuous_k : Continuous k := continuous_const.sub continuous_cos

lemma k_nonneg (x : ℝ) : 0 ≤ k x := sub_nonneg.mpr (cos_le_one _)

lemma k_le (x : ℝ) : k x ≤ 2 := by
  unfold k
  est [neg_one_le_cos x]

noncomputable def K (x : ℝ) := k x / x ^ 2

noncomputable def S (x : ℝ) := s x / x ^ 3

lemma K_nonneg (x : ℝ) : 0 ≤ K x := div_nonneg (k_nonneg _) (sq_nonneg _)

lemma S_pos {x} (hx : 0 < x) : 0 < S x := div_pos (s_pos hx) (pow_pos hx _)

open Poly

private lemma sign_of_deriv {f f' : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (h0 : f 0 = 0) (a : ℝ)
    (hs : ∀ x, 0 < x → 0 ≤ a * f' x)
    (x : ℝ) (hx : 0 < x) : 0 ≤ a * f x := by
  have hm : MonotoneOn (fun x => a * f x) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (continuous_const.mul hc).continuousOn (f' := fun x => a * f' x) ?_ ?_
    · rw [interior_Ici]
      exact fun x hx => ((hd x hx).const_mul _).hasDerivWithinAt
    · rw [interior_Ici]
      exact hs
  simpa only [h0, mul_zero] using hm Set.self_mem_Ici hx.le hx.le

/-- First n terms for k/x². -/
def kt : ℕ → Poly
  | 0 => nil
  | n + 1 => untilt 2 (cons 1 (-(untilt 3 (kt n))))

/-- First n terms for s/x³. -/
def st (n : ℕ) := untilt 3 (kt n)

private def KS (n : ℕ) := ∀ x : ℝ, 0 < x →
  0 ≤ (-1) ^ n * (k x - x ^ 2 * (kt n).eval (x ^ 2))

-- Integrating Taylor inequalities via s' = k and k' = x - s.
private lemma st_sign {n} (h : KS n) : ∀ x : ℝ, 0 < x →
    0 ≤ (-1) ^ n * (s x - x ^ 3 * (st n).eval (x ^ 2)) := by
  refine sign_of_deriv (continuous_s.sub ((continuous_id.pow 3).mul
    ((st n).continuous.comp (continuous_id.pow 2)))) ?_ ?_ _ h
  · intro x hx
    refine (hasDeriv_s x).sub ?_
    have hd := (st n).hasDeriv_tilt 3 hx.ne'
    rw [show tilt 3 (st n) = kt n from tilt_untilt (.inl (by decide)) _] at hd
    exact hd
  · simp [s]

private lemma kt_sign (n : ℕ) : KS n := by
  induction n with
  | zero =>
    intro x _
    change 0 ≤ (-1) ^ 0 * (k x - x ^ 2 * 0)
    rw [pow_zero, one_mul, mul_zero, sub_zero]
    exact k_nonneg _
  | succ n ih =>
    refine sign_of_deriv (continuous_k.sub ((continuous_id.pow 2).mul
      ((kt (n + 1)).continuous.comp (continuous_id.pow 2))))
      (f' := fun x => -(s x - x ^ 3 * (st n).eval (x ^ 2))) ?_ ?_ _ ?_
    · intro x hx
      have hd := (kt (n + 1)).hasDeriv_tilt 2 hx.ne'
      refine ((hasDeriv_k x).sub hd).congr_deriv ?_
      rw [show tilt 2 (kt (n + 1)) = cons 1 (-(st n)) from tilt_untilt (.inl (by decide)) _,
        eval_cons, eval_neg, Rat.cast_one, show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
      unfold s
      est
    · simp [k]
    · intro x hx
      rw [pow_succ, mul_assoc, neg_one_mul, neg_neg]
      exact st_sign ih x hx

lemma K_lo {x} (hx : 0 < x) : (kt 8).eval (x ^ 2) ≤ K x := by
  have h := kt_sign 8 x hx
  unfold K
  est [hx, h]

lemma K_hi {x} (hx : 0 < x) : K x ≤ (kt 7).eval (x ^ 2) := by
  have h := kt_sign 7 x hx
  unfold K
  est [hx, h]

lemma S_lo {x} (hx : 0 < x) : (st 8).eval (x ^ 2) ≤ S x := by
  have h := st_sign (kt_sign 8) x hx
  unfold S
  est [hx, h]

lemma S_hi {x} (hx : 0 < x) : S x ≤ (st 7).eval (x ^ 2) := by
  have h := st_sign (kt_sign 7) x hx
  unfold S
  est [hx, h]

/-! ## Accuracy at zero -/

local notation "𝓝+" => 𝓝[>] (0 : ℝ)

/-- `f x ≈ p(x²)`, to order d. -/
structure Approx (d : ℕ) (f p : ℝ → ℝ) : Prop where
  smooth : ContDiffAt ℝ 5 p 0
  error : Tendsto (fun x => (f x - p (x ^ 2)) / x ^ d) 𝓝+ (𝓝 0)

namespace Approx

variable {d : ℕ} {f g p q : ℝ → ℝ}

lemma tends_right (h : Approx d f p) : Tendsto (fun x => p (x ^ 2)) 𝓝+ (𝓝 (p 0)) := by
  have ht := near_zero.pow 2
  rw [zero_pow two_ne_zero] at ht
  exact h.smooth.continuousAt.tendsto.comp ht

lemma tends (h : Approx d f p) : Tendsto f 𝓝+ (𝓝 (p 0)) := by
  have ht := (h.error.mul (near_zero.pow d)).add h.tends_right
  rw [zero_mul, zero_add] at ht
  exact ht.congr' (near_pos.mono fun x hx => by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hx.ne'), sub_add_cancel])

lemma of_eq (hp : ContDiffAt ℝ 5 p 0) (h : ∀ x, f x = p (x ^ 2)) :
    Approx d f p := by
  refine ⟨hp, ?_⟩
  simp only [h, sub_self, zero_div]
  exact tendsto_const_nhds

lemma const (d) (c : ℝ) : Approx d (fun _ => c) (fun _ => c) :=
  of_eq contDiffAt_const fun _ => rfl

lemma sq (d) : Approx d (fun x => x ^ 2) (fun x => x) :=
  of_eq contDiffAt_id fun _ => rfl

lemma sub (hf : Approx d f p) (hg : Approx d g q) :
    Approx d (fun x => f x - g x) (fun x => p x - q x) := by
  have ht := hf.error.sub hg.error
  rw [sub_self] at ht
  refine ⟨hf.smooth.sub hg.smooth, ht.congr fun x => ?_⟩
  est

lemma mul (hf : Approx d f p) (hg : Approx d g q) :
    Approx d (fun x => f x * g x) (fun x => p x * q x) := by
  have ht := (hf.error.mul hg.tends).add (hf.tends_right.mul hg.error)
  rw [zero_mul, mul_zero, add_zero] at ht
  refine ⟨hf.smooth.mul hg.smooth, ht.congr fun x => ?_⟩
  est

lemma pow (hf : Approx d f p) (n : ℕ) :
    Approx d (fun x => f x ^ n) (fun x => p x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const ..
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma div (hf : Approx d f p) (hg : Approx d g q) (hq : q 0 ≠ 0) :
    Approx d (fun x => f x / g x) (fun x => p x / q x) := by
  have hnum := hf.error.sub ((hf.tends_right.div hg.tends_right hq).mul hg.error)
  have ht := hnum.div hg.tends hq
  rw [mul_zero, sub_self, zero_div] at ht
  refine ⟨hf.smooth.div hg.smooth hq, ht.congr' ?_⟩
  filter_upwards [hg.tends.eventually (eventually_ne_nhds hq),
      hg.tends_right.eventually (eventually_ne_nhds hq)] with x hx hy
  simp only [Pi.div_apply]
  est [hx, hy]

lemma flat_tendsto (hf : Approx d f p) (P : Poly) (hp : ∀ y, p y = P.eval y)
    (n : ℕ) (h : flat n P) (hd : d < 2 * n) :
    Tendsto (fun x => f x / x ^ d) 𝓝+ (𝓝 0) := by
  have ht := hf.error.add (Poly.flat_tendsto h hd)
  rw [add_zero] at ht
  exact ht.congr fun x => by rw [hp, sub_div, sub_add_cancel]

private lemma squeeze {P Q : Poly}
    (lo : ∀ x, 0 < x → P.eval (x ^ 2) ≤ f x)
    (hi : ∀ x, 0 < x → f x ≤ Q.eval (x ^ 2))
    (hq : flat 5 (Q - P)) (hd : d < 10) :
    Approx d f P.eval := by
  refine ⟨P.smooth.contDiffAt, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (Poly.flat_tendsto hq hd) ?_ ?_⟩
  · exact near_pos.mono fun x hx => div_nonneg (sub_nonneg.mpr (lo x hx)) (pow_pos hx _).le
  · filter_upwards [near_pos] with x hx
    rw [eval_sub]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hi x hx) _) (pow_pos hx _).le

end Approx

lemma approx_K {d} (hd : d < 10) : Approx d K (kt 8).eval :=
  Approx.squeeze (fun _ => K_lo) (fun _ => K_hi) (by decide +kernel) hd

lemma approx_S {d} (hd : d < 10) : Approx d S (st 8).eval :=
  Approx.squeeze (fun _ => S_lo) (fun _ => S_hi) (by decide +kernel) hd

lemma st_ne : (st 8).eval 0 ≠ 0 := by
  rw [← Rat.cast_zero (α := ℝ), ← check_eq, Rat.cast_zero]
  exact Rat.cast_ne_zero.mpr (by decide +kernel)

noncomputable section
open Set MeasureTheory

/-! ## Tail integrals -/

/-- Conditions for tail integrals. -/
structure Decays (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f (Ioi 0)
  tendsto : Tendsto f atTop (𝓝 0)
  integrable {x} : 0 < x → IntegrableOn f (Ioi x)

/-- Tail integral with positive cutoff. -/
def cut (f : ℝ → ℝ) (x : ℝ) := ∫ v in Ioi x, f v

variable {f g : ℝ → ℝ} {x : ℝ}

lemma cut_tendsto (f) : Tendsto (cut f) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

lemma Decays.hasDeriv (hf : Decays f) (hx : 0 < x) :
    HasDerivAt (cut f) (-f x) x := by
  have hn : Ioi 0 ∈ 𝓝 x := lt_mem_nhds hx
  have hd := intervalIntegral.integral_hasDerivAt_right (a := x) (by simp)
    ⟨_, hn, hf.continuous.aestronglyMeasurable measurableSet_Ioi⟩
    (hf.continuous.continuousAt hn)
  refine (hd.const_sub (cut f x)).congr_of_eventuallyEq ?_
  filter_upwards [hn] with y hy
  exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi
    (hf.integrable hx) (hf.integrable hy))

lemma Decays.sub (hf : Decays f) (hg : Decays g) : Decays (fun x => f x - g x) :=
  ⟨hf.continuous.sub hg.continuous, tendstoEnd (hf.tendsto.sub hg.tendsto) (sub_self _),
    fun hx => (hf.integrable hx).sub (hg.integrable hx)⟩

lemma of_bound (hf : ContinuousOn f (Ioi 0)) {a : ℝ} (ha : 1 < a)
    (h : ∀ x > 0, ∃ C : ℝ, ∀ y > x, ‖f y‖ ≤ C * y ^ (-a)) : Decays f := by
  refine ⟨hf, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h 1 zero_lt_one
    exact squeeze_zero_norm' ((eventually_gt_atTop 1).mono hC)
      (tendstoEnd ((tendsto_rpow_neg_atTop (zero_lt_one.trans ha)).const_mul C) (mul_zero _))
  · intro x hx
    obtain ⟨C, hC⟩ := h x hx
    have hi := integrableOn_Ioi_rpow_of_lt (neg_lt_neg ha) hx
    exact (Integrable.const_mul hi C).mono'
      ((hf.mono (Ioi_subset_Ioi hx.le)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono hC)

structure Bdd (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  bound : ∃ C, ∀ x, |f x| ≤ C

lemma bdd_const (c : ℝ) : Bdd (fun _ => c) :=
  ⟨continuous_const, _, fun _ => le_rfl⟩

lemma bdd_sin : Bdd sin := ⟨continuous_sin, 1, abs_sin_le_one⟩

lemma bdd_k : Bdd k := ⟨continuous_k, 2, fun x => (abs_of_nonneg (k_nonneg _)).trans_le (k_le x)⟩

lemma Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x - g x) := by
  obtain ⟨C, hc⟩ := hf.bound
  obtain ⟨D, hd⟩ := hg.bound
  exact ⟨hf.continuous.sub hg.continuous, C + D, fun x => by est [hc x, hd x]⟩

lemma Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x + g x) := by
  obtain ⟨C, hc⟩ := hf.bound
  obtain ⟨D, hd⟩ := hg.bound
  exact ⟨hf.continuous.add hg.continuous, C + D, fun x => by est [hc x, hd x]⟩

lemma Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x * g x) := by
  obtain ⟨C, hc⟩ := hf.bound
  obtain ⟨D, hd⟩ := hg.bound
  exact ⟨hf.continuous.mul hg.continuous, C * D, fun x => by est [hc x, hd x]⟩

lemma Bdd.pow (hf : Bdd f) (n : ℕ) : Bdd (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact bdd_const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma Bdd.decay (hf : Bdd f) {n : ℕ} (hn : 1 < n) :
    Decays (fun x => f x / s x ^ n) := by
  refine of_bound (hf.continuous.continuousOn.div (continuous_s.pow n).continuousOn
    (fun _ hx => pow_ne_zero n (s_pos hx).ne')) (Nat.one_lt_cast.mpr hn) ?_
  intro x hx
  obtain ⟨C, hc⟩ := hf.bound
  let D := 1 + (s x)⁻¹
  refine ⟨C * D ^ n, fun y hy => ?_⟩
  have hp := hx.trans hy
  have hs := s_pos hp
  have hlo := (monotone_of_hasDerivAt_nonneg hasDeriv_s k_nonneg) hy.le
  have hr : y / s y ≤ D := by
    dsimp only [D]
    est [hlo, s_pos hx, show s y = y - sin y from rfl, sin_le_one y]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hs n), rpow_neg hp.le,
    rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp n),
    div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  exact mul_le_mul (hc y) (pow_le_pow_left₀ (div_pos hp hs).le hr n)
    (pow_nonneg (div_pos hp hs).le n) ((abs_nonneg _).trans (hc y))

/-! ## Some comparison principles -/

lemma mono_of_deriv {D : Set ℝ} (hc : Convex ℝ D)
    (h : ∀ x ∈ D, ∃ v, HasDerivAt f v x ∧ 0 ≤ v) : MonotoneOn f D := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg hc (f' := deriv f) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hd, _⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_, hd, _⟩ := h x (interior_subset hx)
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  · intro x hx
    obtain ⟨_, hd, hp⟩ := h x (interior_subset hx)
    exact hd.deriv.symm ▸ hp

lemma anti_of_deriv {D : Set ℝ} (hc : Convex ℝ D)
    (h : ∀ x ∈ D, ∃ v, HasDerivAt f v x ∧ v ≤ 0) : AntitoneOn f D := by
  have hm : MonotoneOn (-f) D := by
    refine mono_of_deriv hc fun x hx => ?_
    obtain ⟨_, hd, hp⟩ := h x hx
    exact ⟨_, hd.neg, neg_nonneg.mpr hp⟩
  exact fun _ hx _ hy h => neg_le_neg_iff.mp (hm hx hy h)

lemma compare_from_top (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ x > 0, ∃ v, HasDerivAt f v x ∧ v ≤ 0)
    (hx : 0 < x) : 0 ≤ f x :=
  le_of_tendsto hf ((eventually_ge_atTop x).mono fun _ hy =>
    (anti_of_deriv (convex_Ioi _) h) hx (hx.trans_le hy) hy)

lemma Decays.cut_eq (hf : Decays f) (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ x > 0, HasDerivAt g (-f x) x)
    (hx : 0 < x) : cut f x = g x := by
  have hd : ∀ y ∈ Ici x, HasDerivAt (-g) (f y) y :=
    fun y hy => (h y (hx.trans_le hy)).neg.congr_deriv (neg_neg _)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hf.integrable hx) hg.neg
  rw [neg_zero, zero_sub, Pi.neg_apply, neg_neg] at hh
  exact hh

private lemma near_le (hx : 0 < x) : ∀ᶠ y in 𝓝+, y ≤ x :=
  near_zero.eventually (ge_mem_nhds hx)

private lemma squeeze_pair {a : ℝ} (ha : 0 < a)
    (hf : AntitoneOn f (Ioc 0 a)) (hg : MonotoneOn g (Ioc 0 a))
    (h : Tendsto (fun x => g x - f x) 𝓝+ (𝓝 0)) :
    ∃ c, f a ≤ c ∧ c ≤ g a ∧ Tendsto f 𝓝+ (𝓝 c) := by
  have hae : a ∈ Ioc 0 a := ⟨ha, le_rfl⟩
  let D := f '' Ioc 0 a
  have haD : f a ∈ D := ⟨a, hae, rfl⟩
  have hu : g a ∈ upperBounds D := by
    rintro _ ⟨x, hx, rfl⟩
    refine sub_nonneg.mp (le_of_tendsto h ?_)
    filter_upwards [near_pos, near_le hx.1] with y hy hyx
    have hy' : y ∈ Ioc 0 a := ⟨hy, hyx.trans hx.2⟩
    exact sub_le_sub (hg hy' hae hy'.2) (hf hy' hx hyx)
  have hs := isLUB_csSup (s := D) ⟨_, haD⟩ ⟨_, hu⟩
  refine ⟨_, hs.1 haD, hs.2 hu, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro c hc
    obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := exists_lt_of_lt_csSup ⟨_, haD⟩ hc
    filter_upwards [near_pos, near_le hx.1] with y hy hyx
    exact hx'.trans_le (hf ⟨hy, hyx.trans hx.2⟩ hx hyx)
  · intro c hc
    filter_upwards [near_pos, near_le ha] with y hy hya
    exact (hs.1 ⟨y, ⟨hy, hya⟩, rfl⟩).trans_lt hc

private lemma limit_of_deriv_small
    (hd : ∀ x > 0, HasDerivAt f (g x) x)
    (hg : Tendsto g 𝓝+ (𝓝 0)) :
    ∃ c, Tendsto f 𝓝+ (𝓝 c) := by
  obtain ⟨a, ha, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hg (Icc_mem_nhds (show -1 < (0 : ℝ) by est) zero_lt_one))
  have h₁ : AntitoneOn (fun x => f x - x) (Ioc 0 a) :=
    anti_of_deriv (convex_Ioc ..) fun x hx =>
      ⟨_, (hd x hx.1).sub (hasDerivAt_id _), sub_nonpos.mpr (hu hx).2⟩
  have h₂ : MonotoneOn (fun x => f x + x) (Ioc 0 a) :=
    mono_of_deriv (convex_Ioc ..) fun x hx =>
      ⟨_, (hd x hx.1).add (hasDerivAt_id _), by est [show -1 ≤ g x from (hu hx).1]⟩
  obtain ⟨_, _, _, ht⟩ := squeeze_pair ha h₁ h₂
    ((tendstoEnd (near_zero.add near_zero) (add_zero _)).congr (fun x => by est))
  exact ⟨_, (ht.add near_zero).congr (fun x => sub_add_cancel ..)⟩

/-! ## Parts -/

def factor (d : ℕ) (x : ℝ) := if Odd d then 1 else log x

/-- Constant (odd d) or log (even d) part of an expansion as x → 0⁺. -/
def Part (d : ℕ) (f : ℝ → ℝ) (c : ℝ) :=
  ∃ p : ℝ → ℝ, ContDiffAt ℝ 5 p 0 ∧
    Tendsto (fun x => (f x - p (x ^ 2) / x ^ d) / factor d x) 𝓝+ (𝓝 c)

namespace Part
variable {d : ℕ} {a b c : ℝ}

lemma odd {p : ℝ → ℝ} (hd : Odd d) (hp : ContDiffAt ℝ 5 p 0)
    (h : Tendsto (fun x => f x - p (x ^ 2) / x ^ d) 𝓝+ (𝓝 c)) :
    Part d f c :=
  ⟨p, hp, h.congr (fun x => by rw [factor, ite_eq_left hd, div_one])⟩

lemma congr (h : Part d f c) (he : ∀ x > 0, f x = g x) : Part d g c := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, h.congr' (near_pos.mono fun x hx => by dsimp only; rw [he x hx])⟩

lemma cast (h : Part d f c) (e : c = a) : Part d f a := e ▸ h

lemma add (hf : Part d f a) (hg : Part d g b) : Part d (fun x => f x + g x) (a + b) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  refine ⟨fun x => p x + q x, hp.add hq, (hf.add hg).congr (fun x => ?_)⟩
  est

lemma mul (a : ℝ) (h : Part d f c) : Part d (fun x => a * f x) (a * c) := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨fun x => a * p x, contDiffAt_const.mul hp, (h.const_mul a).congr (fun x => ?_)⟩
  est

lemma raise (h : Part d f c) : Part (d + 2) f c := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨fun x => p x * x, hp.mul contDiffAt_id, h.congr' ?_⟩
  filter_upwards [near_pos] with x hx
  rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hx.ne')]
  simp only [factor, Nat.odd_add, even_two, iff_true]

lemma boundary {p : ℝ → ℝ} (hd : Odd d) (hf : Approx d f p) :
    Part d (fun x => f x / x ^ d) 0 :=
  odd hd hf.smooth (hf.error.congr fun _ => sub_div ..)

open Poly

/-- Extract the log coefficient by a residue calculation. -/
lemma residue (hd : ¬Odd d) (hf : Decays f) (p : Poly)
    (h : Tendsto
      (fun x => (x ^ (d + 1) * f x - (tilt (-d) p).eval (x ^ 2) + c * x ^ d) / x ^ (d + 1))
      𝓝+ (𝓝 0)) :
    Part d (cut f) c := by
  let F x := cut f x + p.eval (x ^ 2) / x ^ d - c * log x
  have hdF (x) (hx : 0 < x) :
      HasDerivAt F (-f x + (tilt (-d) p).eval (x ^ 2) / x ^ (d + 1) - c * x⁻¹) x :=
    ((hf.hasDeriv hx).add (hasDeriv_div p d hx.ne')).sub
      ((hasDerivAt_log hx.ne').const_mul _)
  have ht : Tendsto
      (fun x => -f x + (tilt (-d) p).eval (x ^ 2) / x ^ (d + 1) - c * x⁻¹)
      𝓝+ (𝓝 0) := by
    refine (tendstoEnd h.neg (neg_zero)).congr' ?_
    filter_upwards [near_pos] with x hx
    rw [add_div, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hx.ne')]
    rw [pow_succ' x d, mul_div_mul_right _ _ (pow_ne_zero _ hx.ne')]
    est
  obtain ⟨_, hlim⟩ := limit_of_deriv_small hdF ht
  have hlog := tendsto_log_nhdsGT_zero
  refine ⟨fun x => -p.eval x, p.smooth.contDiffAt.neg,
    (tendstoEnd ((hlim.div_atBot hlog).add_const c) (zero_add _)).congr' ?_⟩
  filter_upwards [hlog.eventually (eventually_lt_atBot 0)] with x hx
  dsimp only [F]
  rw [factor, ite_eq_right hd, neg_div, sub_neg_eq_add,
    sub_div, mul_div_cancel_right₀ _ hx.ne, sub_add_cancel]

end Part

open Poly

def primitive (d : ℕ) (p : Poly) (x : ℝ) :=
  (untilt (-d) p).eval (x ^ 2) / x ^ d

lemma hasDeriv_primitive {d : ℕ} (hd : Odd d) (p : Poly) (hx : 0 < x) :
    HasDerivAt (primitive d p) (p.eval (x ^ 2) / x ^ (d + 1)) x := by
  have hj : Odd (-(d : ℤ)) := by
    obtain ⟨n, hn⟩ := hd
    exact ⟨-n - 1, by omega⟩
  have h := (untilt (-d) p).hasDeriv_div d hx.ne'
  rw [tilt_untilt (.inr hj)] at h
  exact h

/-- Bound the constant part of the integral, using a pair of Laurent
bounds that match in negative powers. -/
lemma enclose {d : ℕ} {a : ℝ} (hf : Decays f) (hd : Odd d) (ha : 0 < a)
    (p q : Poly)
    (hb : ∀ x ∈ Ioc 0 a, p.eval (x ^ 2) ≤ x ^ (d + 1) * f x ∧ x ^ (d + 1) * f x ≤ q.eval (x ^ 2))
    (n : ℕ) (hn : d < 2 * n) (h : flat n (untilt (-d) q - untilt (-d) p)) :
    ∃ c, Part d (cut f) c ∧ primitive d p a ≤ c - cut f a ∧ c - cut f a ≤ primitive d q a := by
  -- Add back a primitive from either side. This gives one decreasing
  -- and one increasing function whose difference goes to zero.
  let G p x := cut f x + primitive d p x
  have hp : AntitoneOn (G p) (Ioc 0 a) := by
    refine anti_of_deriv (convex_Ioc ..) fun x hx =>
      ⟨_, (hf.hasDeriv hx.1).add (hasDeriv_primitive hd p hx.1), ?_⟩
    est [(hb x hx).1, pow_pos hx.1 (d + 1)]
  have hq : MonotoneOn (G q) (Ioc 0 a) := by
    refine mono_of_deriv (convex_Ioc ..) fun x hx =>
      ⟨_, (hf.hasDeriv hx.1).add (hasDeriv_primitive hd q hx.1), ?_⟩
    est [(hb x hx).2, pow_pos hx.1 (d + 1)]
  have ht : Tendsto (fun x => G q x - G p x) 𝓝+ (𝓝 0) :=
    (flat_tendsto h hn).congr fun x => by
      dsimp only [G, primitive]
      rw [eval_sub, sub_div, add_sub_add_left_eq_sub]
  obtain ⟨c, h₁, h₂, hlim⟩ := squeeze_pair ha hp hq ht
  have hpart : Part d (cut f) c := by
    refine Part.odd hd (untilt (-d) p).smooth.contDiffAt.neg
      (hlim.congr fun x => ?_)
    dsimp only [G, primitive]
    rw [neg_div, sub_neg_eq_add]
  exact ⟨c, hpart, le_sub_iff_add_le'.mpr h₁, sub_le_iff_le_add'.mpr h₂⟩

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP
