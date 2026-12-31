module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Bessel.RegularModifiedBesselSolution
import OAI.Analysis.AsymptoticField.JetScale
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The bore Dirichlet-to-Neumann symbol

From the sizes and recurrences in `Bessel`:
`riccati`, positivity and `P_mono`, symbol estimate `cjet_P`,
and `high` (three-term expansion).
We also study ratios of the regular solution
(`gap` records exponential separation; oriented so
an inward numerator gets smaller).
Jets separate the near layer, with derivatives adapted to the thickness,
from the far tail, where we use exact vanishing.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Flat
open Analysis.AsymptoticField Filter Set
open scoped Topology

variable [Scale]

namespace Bessel

section

/-- Shifted ratio. -/
def D (l : ℕ) (k : 𝓡) : 𝓡 :=
  j (l + 1) k / ((2 * l + 1 : 𝓡) * j l k)

theorem D_den (l : ℕ) (k : 𝓡) : (2 * l + 1 : 𝓡) * j l k ≠ 0 :=
  mul_ne_zero (odd_pos l).ne' (j_ne l k)

theorem D_mul (l : ℕ) (k : 𝓡) :
    D l k * ((2 * l + 1 : 𝓡) * j l k) = j (l + 1) k :=
  div_mul_cancel₀ _ (D_den l _)

theorem D_pos (l : ℕ) (k : 𝓡) : 0 < D l k :=
  div_pos (j_pos ..) (mul_pos (odd_pos _) (j_pos ..))

theorem regular_D (l : ℕ) : Regular (D l) :=
  ((regular_j (l + 1)).div ((RegularOn.const _).mul (regular_j l)) (fun _ _ => D_den l _) : _)

theorem norm_D (l : ℕ) (k : 𝓡) : ‖D l k‖ = K[k]⁻¹ := by
  rw [D, norm_div, norm_mul, norm_odd, one_mul, norm_j, norm_j, A_succ]
  trop [A_pos l k]

theorem cjet_D (l : ℕ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ K[k]} (D l) k K[k]⁻¹ := by
  refine ((cjet_j (l + 1) k).div ((JetBound.const _).mul (cjet_j l k)) (D_den l _)
    (by rw [norm_mul, norm_j])).mono ?_
  rw [norm_odd, one_mul, A_succ]
  trop [A_pos l k]

theorem P_eq (l : ℕ) (k : 𝓡) :
    P l k = l + k^2 * D l k := by rw [P, mul_div_assoc, D]

theorem P_neg (l : ℕ) (k : 𝓡) : P l (-k) = P l k := by
  rw [P, P, neg_sq, j_neg, j_neg]

theorem regular_P (l : ℕ) : Regular (P l) := by
  rw [funext (P_eq l)]
  exact (RegularOn.const _).add ((RegularOn.id.pow 2).mul (regular_D l))

theorem cjet_P (l : ℕ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ K[k]} (P l) k K[k] := by
  rw [funext (P_eq l)]
  refine ((JetBound.const _).add (((cjet_id k).pow 2).mul (cjet_D l k))).mono ?_
  trop [IsUltrametricDist.norm_natCast_le_one 𝓡 l]

theorem P_nonneg (l : ℕ) (k : 𝓡) : 0 ≤ P l k := by
  rw [P_eq]
  exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (D_pos ..).le)

theorem P_pos (l : ℕ) {k : 𝓡} (hk : k ≠ 0) : 0 < P l k := by
  rw [P_eq]
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (mul_pos (sq_pos_of_ne_zero hk) (D_pos ..))

theorem norm_P_eq (l : ℕ) (k : 𝓡) :
    ‖P l k‖ = max ‖(l : 𝓡)‖ (‖k‖^2 * K[k]⁻¹) := by
  rw [P_eq, norm_add_of_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (D_pos ..).le),
    norm_mul, norm_pow, norm_D]

theorem norm_P (l : ℕ) {k : 𝓡} (hk : 1 ≤ ‖k‖) :
    ‖P l k‖ = ‖k‖ := by
  rw [norm_P_eq, max_eq_right hk]
  trop [hk, IsUltrametricDist.norm_natCast_le_one 𝓡 l]

theorem norm_P' {l : ℕ} (hl : l ≠ 0) (k : 𝓡) :
    ‖P l k‖ = K[k] := by
  rcases le_total 1 ‖k‖ with h | h
  · rw [norm_P l h, max_eq_right h]
  · rw [norm_P_eq, norm_natCast_col hl, max_eq_left h]
    trop [h]

theorem P_ne {l : ℕ} (hl : l ≠ 0) (k : 𝓡) : P l k ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_P' hl]; trop [])

theorem D_mul_j (l : ℕ) (k : 𝓡) :
    D l k * j l k = j (l + 1) k / (2 * l + 1 : 𝓡) := by
  rw [eq_div_iff (odd_pos l).ne', mul_assoc, mul_comm (j l k), D_mul]

def q (k Y : 𝓡) := k^2 * (2 * Y)

theorem iFun_wall (l : ℕ) (k : 𝓡) : iFun l (1 / 2) k = 1 := by
  rw [iFun, mul_one_div_cancel (by norm_num : (2 : 𝓡) ≠ 0), mul_one, ← j, div_self (j_ne _ _)]

theorem q_wall (k : 𝓡) : q k (1 / 2) = k ^ 2 := by simp [q]

theorem iFun_mul_j (l : ℕ) (Y k : 𝓡) :
    iFun l Y k * j l k = J l (q k Y) (w k) :=
  div_mul_cancel₀ _ (j_ne _ _)

theorem recurrence_iFun (l : ℕ) {Y k : 𝓡} (hd : (q k Y, w k) ∈ domain) :
    iFun l Y k =
      (2 * (l + 1 : 𝓡) * iFun (l + 1) Y k +
        q k Y * iFun (l + 2) Y k * D (l + 1) k) * D l k := by
  apply mul_right_cancel₀ (D_den l k)
  rw [mul_left_comm, iFun_mul_j, mul_assoc _ (D l k), D_mul,
    add_mul _ _ (j _ _),
    mul_assoc, iFun_mul_j, mul_assoc _ (D _ _), D_mul_j,
    ← mul_div_assoc, mul_assoc (q _ _), iFun_mul_j]
  linear_combination recurrence l hd

theorem dom_wall (k : 𝓡) : (q k (1 / 2), w k) ∈ domain := (q_wall k).symm ▸ dom_k k

theorem recurrence_D (l : ℕ) (k : 𝓡) :
    (2 * l + 2 : 𝓡) * D l k + k^2 * D (l + 1) k * D l k = 1 := by
  simpa only [iFun_wall, mul_one, q_wall, mul_add, add_mul] using
    (recurrence_iFun l (dom_wall k)).symm

theorem der_w (k : 𝓡) : HasDerivAt w (k / w k) k := by
  refine ((hasDerivAt_csqrt (den_pos k)).comp k
    (((hasDerivAt_id' k).fun_pow 2).const_add 1)).congr_deriv ?_
  rw [← w, mul_inv_rev]
  push_cast
  ring

theorem der_j (l : ℕ) (k : 𝓡) :
    HasDerivAt (j l) ((k * D l k - k / w k) * j l k) k := by
  obtain ⟨hd, he⟩ := differential l (dom_k k)
  have hh := hd.comp_hasDerivAt k (((hasDerivAt_id' k).fun_pow 2).prodMk (der_w k))
  unfold Function.comp at hh
  refine hh.congr_deriv ?_
  rw [he, sub_mul, mul_assoc k, D_mul_j, coef, mul_inv_rev]
  push_cast
  rw [← j, ← j]
  ring

-- Log derivative of a ratio.
theorem der_ratio {f g : 𝓡 → 𝓡} {x a b : 𝓡}
    (hf : HasDerivAt f (a * f x) x) (hg : HasDerivAt g (b * g x) x) (hx : g x ≠ 0) :
    HasDerivAt (fun y => f y / g y) ((a - b) * (f x / g x)) x := by
  refine (hf.div hg hx).congr_deriv ?_
  field_simp

theorem der_D (l : ℕ) (k : 𝓡) :
    HasDerivAt (D l) ((k * D (l + 1) k - k * D l k) * D l k) k := by
  have hd := (der_j l k).const_mul (2 * l + 1 : 𝓡)
  rw [mul_left_comm _ (_ - _)] at hd
  have hh := der_ratio (der_j (l + 1) k) hd (D_den l k)
  rw [sub_sub_sub_cancel_right] at hh
  exact hh

def V (l : ℕ) (k : 𝓡) : 𝓡 :=
  1 - 2 * l * D l k - k^2 * D l k ^ 2

theorem der_P (l : ℕ) (k : 𝓡) :
    HasDerivAt (P l) (k * V l k) k := by
  rw [funext (P_eq l)]
  refine ((((hasDerivAt_id' k).fun_pow 2).mul (der_D l k)).const_add _).congr_deriv ?_
  unfold V
  push_cast
  linear_combination k * recurrence_D l k

/-- Modified Bessel equation, Riccati form. -/
theorem riccati (l : ℕ) (k : 𝓡) :
    k * (k * V l k) = (k^2 + (l : 𝓡)^2) - P l k ^ 2 := by
  rw [V, P_eq]
  ring

end

/-!
## Monotonicity of impedance
-/

section

private theorem variance {f : 𝓡 → 𝓡} (hf : NearlyInternal f) (hp : ∀ t, 0 ≤ f t)
    (l : ℕ) (a : 𝓡) (he : moment l (fun t => c t * f t) = a * moment l f) :
    0 ≤ moment l f - moment (l + 1) f - a^2 * moment l f := by
  let F t := (c t - a)^2 * f t
  have hn : NearlyInternal F := ((regular_c.ni.sub (NearlyInternalOn.const a)).pow 2).mul hf
  have h : 0 ≤ moment l F :=
    intervalIntegral_nonneg (by tiny_linarith only)
      ((hn.mul (regular_weight l).ni).mono (subset_univ _))
      (fun t _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hp _)) (weight_nonneg ..))
  refine h.trans (le_of_eq ?_)
  have hc := regular_c.ni.mul hf
  have hc2 := (regular_c.ni.pow 2).mul hf
  rw [show F = fun t => c t ^ 2 * f t - (2 * a) * (c t * f t) + a^2 * f t from
      funext fun t => by unfold F; ring,
    (functional _).add (hc2.sub ((NearlyInternalOn.const _).mul hc))
      ((NearlyInternalOn.const _).mul hf),
    (functional _).sub hc2 ((NearlyInternalOn.const _).mul hc), moment_const_mul _ _ hc,
    moment_const_mul _ _ hf, moment_c_sq _ hf, he]
  ring

private theorem mean (l : ℕ) (k : 𝓡) :
    moment l (fun t => c t * e (k^2) (w k) t) =
      (|k| * D l k) * moment l (e (k^2) (w k)) := by
  apply mul_left_cancel₀ (odd_pos l).ne'
  rw [moment_c_e _ (dom_k _), funext (g_of_nonneg (sq_nonneg k) (w k)),
    moment_const_mul _ _ (ni_e (dom_k k)), csqrt_sq_eq_abs, ← j_eq, ← j_eq,
    ← D_mul]
  ring

theorem V_nonneg (l : ℕ) (k : 𝓡) : 0 ≤ V l k := by
  -- The Riccati expression V actually exceeds the variance by D.
  have h := variance (ni_e (dom_k k)) (e_k_nonneg k) l _ (mean l k)
  rw [← j_eq, ← j_eq, mul_pow, sq_abs] at h
  suffices hv : 0 ≤ V l k - D l k from
    le_trans (D_pos ..).le (sub_nonneg.mp hv)
  apply nonneg_of_mul_nonneg_left _ (j_pos l k)
  refine h.trans (le_of_eq ?_)
  rw [V, ← D_mul]
  ring

theorem P_mono (l : ℕ) (k : 𝓡) {a b : 𝓡} (ha : 0 ≤ a) (h : a ≤ b) :
    P l (k * a) ≤ P l (k * b) := by
  have hn : NearlyInternalOn (fun x => P l (k * x)) (Icc a b) :=
    (regular_P l).ni.comp ((NearlyInternalOn.const k).mul NearlyInternalOn.id) (mapsTo_univ ..)
  apply hn.le_of_deriv_nonneg h
  intro x hx
  refine ⟨_, (der_P l _).comp x ((hasDerivAt_id' x).const_mul k), ?_⟩
  rw [mul_one, mul_assoc k, mul_right_comm, ← sq]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (ha.trans hx.1.le) (V_nonneg ..))

end

/-!
## Two lower-order terms for impedance by Riccati bootstrap

High frequency: factor the difference of squares and use positivity
to estimate `P - |k|` in the jet ball. Rewrite Riccati about `|k| - 1/2`
to bootstrap the size of the new error `E`:
the residual has size at most `E` while small; Euler costs order zero.
-/

section

def euler (f : 𝓡 → 𝓡) (k : 𝓡) : 𝓡 := k * deriv f k

private theorem cjet_euler {k : 𝓡} {f : 𝓡 → 𝓡} {B : ℝ}
    (hf : JetBound {v | ‖v‖ ≤ K[k]} f k B) :
    JetBound {v | ‖v‖ ≤ K[k]} (euler f) k B := by
  unfold euler
  rw [deriv_as_dirDerivWithin]
  refine ((cjet_id k).mul (hf.dirDerivWithin_of_width 1 (r := K[k]) (by trop []) ?_)).mono
    (by trop [hf.nonneg])
  intro c hc
  simpa using hc.le

theorem euler_P (l : ℕ) (k : 𝓡) :
    euler (P l) k = k^2 + l^2 - P l k ^ 2 := by
  rw [euler, (der_P ..).deriv, riccati]

theorem cjet_remainder (l : ℕ) {k : 𝓡} (hk : 1 < ‖k‖) :
    JetBound {v | ‖v‖ ≤ K[k]} (fun x => P l x - |x|) k 1 := by
  have hp := cjet_P l k
  have hn : k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hk)
  have hd {x : 𝓡} (h : x ≠ 0) : P l x + |x| ≠ 0 :=
    (add_pos_of_pos_of_nonneg (P_pos l h) (abs_nonneg _)).ne'
  refine ((((JetBound.const ((l : 𝓡)^2)).sub (cjet_euler hp)).div (hp.add (cjet_abs hn))
    (hd hn) ?_).mono ?_).congr ?_
  · rw [norm_add_of_nonneg (P_nonneg ..) (abs_nonneg _), norm_abs_eq_norm, norm_P l hk.le,
      max_eq_right hk.le]
  · rw [norm_pow, max_self]
    trop [IsUltrametricDist.norm_natCast_le_one 𝓡 l]
  · filter_upwards [eventually_ne_nhds hn] with x hx
    rw [euler_P, eq_div_iff (hd hx), mul_comm, ← sq_sub_sq, sq_abs]
    ring

def E (l : ℕ) (x : 𝓡) : 𝓡 :=
  P l x - |x| + 1 / 2

def c0 (l : ℕ) : 𝓡 :=
  (l : 𝓡)^2 - 1 / 4

theorem norm_c0 (l : ℕ) : ‖c0 l‖ ≤ 1 := by
  unfold c0
  trop [IsUltrametricDist.norm_natCast_le_one 𝓡 l]

variable {x : 𝓡}

private theorem euler_abs (hx : x ≠ 0) :
    ∃ d, HasDerivAt (fun y => |y|) d x ∧ x * d = |x| := by
  rcases hx.lt_or_gt with h | h
  · refine ⟨_, (hasDerivAt_id' x).neg.congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun _ hy => abs_of_neg hy), ?_⟩
    rw [abs_of_neg h, mul_neg, mul_one]
  · refine ⟨_, (hasDerivAt_id' x).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun _ hy => abs_of_pos hy), ?_⟩
    rw [abs_of_pos h, mul_one]

def residual (l : ℕ) (x : 𝓡) : 𝓡 :=
  E l x - E l x ^ 2 - euler (E l) x

theorem E_eq (l : ℕ) (hx : x ≠ 0) :
    E l x = (c0 l + residual l x) / (2 * |x|) := by
  obtain ⟨d, hd, he⟩ := euler_abs hx
  have hh : HasDerivAt (E l) (x * V l x - d) x :=
    ((der_P l x).sub hd).add_const _
  rw [eq_div_iff (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hx)), residual, euler, hh.deriv,
    mul_sub x, riccati, he, E, c0]
  linear_combination - sq_abs x

private theorem cjet_residual (l : ℕ) {B : ℝ}
    (h : JetBound {v | ‖v‖ ≤ K[x]} (E l) x B) (hb : B ≤ 1) :
    JetBound {v | ‖v‖ ≤ K[x]} (residual l) x B := by
  exact ((h.sub (h.pow 2)).sub (cjet_euler h)).mono (by trop [hb, h.nonneg])

theorem cjet_E (l : ℕ) (hx : 1 < ‖x‖) :
    JetBound {v | ‖v‖ ≤ K[x]} (E l) x ‖x‖⁻¹ := by
  have h : JetBound {v | ‖v‖ ≤ K[x]} (E l) x 1 :=
    ((cjet_remainder l hx).add (JetBound.const _)).mono (by trop [])
  have hn : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  refine ((((JetBound.const (c0 l)).add (cjet_residual l h le_rfl)).div
    ((JetBound.const 2).mul (cjet_abs hn)) (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hn)) ?_).mono
      ?_).congr ((eventually_ne_nhds hn).mono fun _ hy => E_eq l hy)
  · rw [norm_mul, norm_abs_eq_norm, max_eq_right hx.le]
  · rw [norm_ofNat_col, one_mul, max_eq_right hx.le, max_eq_right (norm_c0 _), one_div]

theorem high (l : ℕ) (x : 𝓡) (hx : 1 < ‖x‖) :
    ‖P l x - (|x| - 1 / 2 + ((l : 𝓡)^2 / 2 - 1 / 8) / |x|)‖ ≤ ‖x‖⁻¹ ^ 2 := by
  have h := (cjet_residual l (cjet_E l hx) (by trop [hx])).norm
  have he : _ = residual l x / (2 * |x|) :=
    calc
      P l x - (|x| - 1 / 2 + ((l : 𝓡)^2 / 2 - 1 / 8) / |x|) =
          E l x - c0 l / (2 * |x|) := by
            rw [E, c0, ← div_div]
            ring
      _ = _ := by
        rw [E_eq l (norm_pos_iff.mp (zero_lt_one.trans hx)), add_div, add_sub_cancel_left]
  rw [he, norm_div, norm_mul, norm_ofNat_col, one_mul, norm_abs_eq_norm]
  trop [h]

end

/-!
## Regular branch ratios
-/

section

def gap (k r t : 𝓡) : 𝓡 := w (k * r) - w (k * t)

/-- Ratio stripped of radial powers. -/
def branch (l : ℕ) (k r t : 𝓡) : 𝓡 :=
  cexp (gap k r t) * (j l (k * r) / j l (k * t))

theorem ratio_eq (l : ℕ) (k r t : 𝓡) :
    ratio l k r t = (r / t)^l * branch l k r t := by
  rw [branch, gap, ratio, mul_left_comm]

variable {k r t : 𝓡}

theorem gap_eq (k r t : 𝓡) :
    gap k r t = k^2 * (r + t) * (r - t) / (w (k * r) + w (k * t)) := by
  rw [gap, eq_div_iff (add_pos (w_pos _) (w_pos _)).ne', mul_comm,
    ← sq_sub_sq, sq_w, sq_w]
  ring

theorem gap_nonpos (k : 𝓡) (hr : 0 ≤ r) (h : r ≤ t) : gap k r t ≤ 0 := by
  rw [gap, sub_nonpos]
  apply csqrt_le_csqrt
  rw [mul_pow, mul_pow]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h _) (sq_nonneg k))

theorem gap_le (k : 𝓡) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    gap k r t ≤ 1 + |k| * (r - t) := by
  have a := w_sub_le (k * r)
  have b := abs_le_w (k * t)
  rw [abs_mul, abs_of_nonneg hr] at a
  rw [abs_mul, abs_of_nonneg ht] at b
  rw [gap, mul_sub]
  tiny_linarith only [a, b]

theorem gap_add (k r s t : 𝓡) :
    gap k r s + gap k s t = gap k r t :=
  sub_add_sub_cancel _ _ _

theorem norm_w_add (x y : 𝓡) :
    ‖(w x + w y)‖ = max K[x] K[y] := by
  rw [norm_add_of_nonneg (w_pos _).le (w_pos _).le, norm_w, norm_w]

theorem K_eq_of_near (h : ‖gap k r t‖ ≤ 1) :
    K[k * r] = K[k * t] := by
  unfold gap at h
  trop [h]

theorem thickness (hr : 0 ≤ r) (ht : 0 < t) (hrt : ‖r‖ ≤ ‖t‖)
    (h : ‖gap k r t‖ ≤ 1) :
    ‖(r - t)‖ ≤ ‖t‖ / K[k * t] := by
  rw [gap_eq, norm_div, norm_mul, norm_mul, norm_pow, norm_add_of_nonneg hr ht.le,
    max_eq_right hrt, norm_w_add] at h
  trop [hrt, h, norm_pos_iff.mpr ht.ne']

theorem gap_exp_zero (ho : ExpOK (gap k r t)) (h : ¬ ‖gap k r t‖ ≤ 1) :
    cexp (gap k r t) = 0 :=
  cexp_eq_zero (lt_of_not_ge fun hn => h (ho.norm_le hn)) (lt_of_not_ge h)

theorem branch_zero (l : ℕ) (ho : ExpOK (gap k r t)) (h : ¬ ‖gap k r t‖ ≤ 1) :
    branch l k r t = 0 := by rw [branch, gap_exp_zero ho h, zero_mul]

theorem ratio_zero (l : ℕ) (ho : ExpOK (gap k r t)) (h : ¬ ‖gap k r t‖ ≤ 1) :
    ratio l k r t = 0 := by rw [ratio_eq, branch_zero l ho h, mul_zero]

section

variable {X : Type} {E : ℕ → Type} [Model X E]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {k r t : X → 𝓡} {S : Set X}

theorem reg_gap (hk : RegularOn k S) (hr : RegularOn r S) (ht : RegularOn t S) :
    RegularOn (fun x => gap (k x) (r x) (t x)) S :=
  ((regular_w.comp (hk.mul hr) (mapsTo_univ _ _)).sub
    (regular_w.comp (hk.mul ht) (mapsTo_univ _ _)) : _)

theorem reg_ratio (l : ℕ) (hk : RegularOn k S) (hr : RegularOn r S) (ht : RegularOn t S)
    (ht' : ∀ x ∈ S, 0 < t x) (h : ∀ x ∈ S, ExpOK (gap (k x) (r x) (t x))) :
    RegularOn (fun x => ratio l (k x) (r x) (t x)) S := by
  have hx := (regular_j l).comp (hk.mul hr) (mapsTo_univ _ _)
  have hy := (regular_j l).comp (hk.mul ht) (mapsTo_univ _ _)
  have hu := (hr.div ht (fun _ hx => (ht' _ hx).ne')).pow l
  exact (((reg_gap hk hr ht).cexp h).mul (hu.mul (hx.div hy (fun _ _ => j_ne _ _))) : _)

end

theorem cont_w : Continuous w :=
  continuousOn_univ.mp regular_w.continuousOn

theorem cont_gap {X : Type} [TopologicalSpace X] {k r t : X → 𝓡} {x : X}
    (hk : ContinuousAt k x) (hr : ContinuousAt r x) (ht : ContinuousAt t x) :
    ContinuousAt (fun x => gap (k x) (r x) (t x)) x :=
  (cont_w.continuousAt.comp (hk.mul hr)).sub (cont_w.continuousAt.comp (hk.mul ht))

theorem near_far {X : Type} [TopologicalSpace X] {g : X → 𝓡} {x : X}
    (hg : ContinuousAt g x) (ho : ExpOK (g x)) (h : ¬ ‖g x‖ ≤ 1) :
    ∀ᶠ y in 𝓝 x, ExpOK (g y) ∧ ¬ ‖g y‖ ≤ 1 :=
  (hg.eventually (isOpen_expOK.mem_nhds ho)).and
    (hg.norm.eventually (isClosed_Iic.isOpen_compl.mem_nhds h))

theorem far_ratio {X : Type} [TopologicalSpace X] {k r t : X → 𝓡} {x : X}
    (l : ℕ) (hg : ContinuousAt (fun y => gap (k y) (r y) (t y)) x)
    (ho : ExpOK (gap (k x) (r x) (t x))) (h : ¬ ‖gap (k x) (r x) (t x)‖ ≤ 1) :
    ∀ᶠ y in 𝓝 x, ratio l (k y) (r y) (t y) = 0 :=
  (near_far hg ho h).mono fun _ hy => ratio_zero l hy.1 hy.2

end

/-!
## Jets compatible with the penetration thickness
-/

section

variable {X : Type} {E : ℕ → Type} [Model X E]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {S : Set X} {x : X}

-- Argument order lets the inner jet specify all the inputs first.
theorem via {Y : Type} {F : ℕ → Type} [Model Y F]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y F]
    {f : X → Y} {g : Y → 𝓡} {A B : ℝ}
    (hf : JetBound S f x A) (hg : JetBound {v | ‖v‖ ≤ A} g (f x) B) :
    JetBound S (fun y => g (f y)) x B :=
  hg.comp_ball hf

variable {k r t : X → 𝓡}

/-- Relative to t-scale for both radii (sufficient for branch).
To estimate ratio we'll additionally bound r at r scale. -/
structure NearJet (S : Set X) (x : X) (k r t : X → 𝓡) : Prop where
  tpos : 0 < t x
  exp : ExpOK (gap (k x) (r x) (t x))
  size : ‖cexp (gap (k x) (r x) (t x))‖ ≤ 1
  near : ‖gap (k x) (r x) (t x)‖ ≤ 1
  ck : JetBound S k x (K[k x * t x] / ‖t x‖)
  cr : JetBound S r x ‖t x‖
  diff : JetBound S (fun y => r y - t y) x (‖t x‖ / K[k x * t x])

namespace NearJet

theorem ct (h : NearJet S x k r t) : JetBound S t x ‖t x‖ := by
  have hc := h.cr.sub h.diff
  simp only [sub_sub_cancel] at hc
  exact hc.mono (by trop [])

theorem kr (h : NearJet S x k r t) :
    JetBound S (fun y => k y * r y) x K[k x * r x] :=
  (h.ck.mul h.cr).mono (by rw [K_eq_of_near h.near]; trop [])

theorem kt (h : NearJet S x k r t) :
    JetBound S (fun y => k y * t y) x K[k x * t x] :=
  (h.ck.mul h.ct).mono (by trop [])

theorem cjet_gap (h : NearJet S x k r t) :
    JetBound S (fun y => gap (k y) (r y) (t y)) x 1 := by
  simp only [gap_eq]
  have hw := (via h.kr (cjet_w _)).add (via h.kt (cjet_w _))
  refine ((((h.ck.pow 2).mul (h.cr.add h.ct)).mul h.diff).div hw
    (add_pos (w_pos _) (w_pos _)).ne' (by rw [norm_w_add])).mono ?_
  rw [K_eq_of_near h.near, max_self, max_self]
  trop []

theorem cjet_branch_exp (h : NearJet S x k r t) (l : ℕ) :
    JetBound S (fun y => branch l (k y) (r y) (t y)) x
      ‖cexp (gap (k x) (r x) (t x))‖ := by
  have he := h.cjet_gap.cexp h.exp le_rfl
  refine (he.mul ((via h.kr (cjet_j l _)).div (via h.kt (cjet_j l _)) (j_ne _ _)
    (norm_j _ _).ge)).mono ?_
  rw [A_congr _ (K_eq_of_near h.near), div_self (A_pos ..).ne', mul_one]

theorem cjet_branch (h : NearJet S x k r t) (l : ℕ) :
    JetBound S (fun y => branch l (k y) (r y) (t y)) x 1 :=
  (h.cjet_branch_exp l).mono h.size

theorem cjet_ratio_rel (h : NearJet S x k r t) (l : ℕ) {a} (hr : JetBound S r x a) :
    JetBound S (fun y => ratio l (k y) (r y) (t y)) x ((a / ‖t x‖)^l) := by
  simp only [ratio_eq]
  exact (((hr.div h.ct h.tpos.ne' le_rfl).pow l).mul (h.cjet_branch l)).mono (mul_one _).le

theorem cjet_ratio (h : NearJet S x k r t) (l : ℕ) :
    JetBound S (fun y => ratio l (k y) (r y) (t y)) x 1 := by
  simpa only [div_self (norm_ne_zero_iff.mpr h.tpos.ne'), one_pow] using h.cjet_ratio_rel l h.cr

end NearJet

end

/-!
## First-order equations for ratios
-/

section

variable {k r s t : 𝓡}

theorem gap_self (k r : 𝓡) : gap k r r = 0 := sub_self _

theorem ratio_self (l : ℕ) (k : 𝓡) (hr : r ≠ 0) :
    ratio l k r r = 1 := by
  rw [ratio_eq, branch, gap_self, div_self hr, div_self (j_ne _ _), cexp_zero,
    one_pow, one_mul, one_mul]

theorem ratio_neg (l : ℕ) (k r t : 𝓡) :
    ratio l (-k) r t = ratio l k r t := by
  simp only [ratio, neg_mul, w_neg, j_neg]

theorem ratio_mul (l : ℕ) (hs : s ≠ 0)
    (h : ExpOK (gap k r s)) (h' : ExpOK (gap k s t)) :
    ratio l k r s * ratio l k s t = ratio l k r t := by
  rw [ratio_eq, ratio_eq, mul_mul_mul_comm, ← mul_pow, div_mul_div_cancel₀ hs,
    branch, branch, mul_mul_mul_comm (cexp _), ← cexp_add h h', gap_add,
    div_mul_div_cancel₀ (j_ne _ _), ratio_eq, branch]

theorem gap_ok_self (k r : 𝓡) : ExpOK (gap k r r) :=
  (gap_self ..).symm ▸ ExpOK.zero

theorem gap_ok_left (h : ExpOK (gap k r t)) :
    ∀ᶠ y in 𝓝 r, ExpOK (gap k y t) :=
  (cont_gap continuousAt_const continuousAt_id continuousAt_const).eventually
    (isOpen_expOK.mem_nhds h)

theorem gap_ok_right (h : ExpOK (gap k r t)) :
    ∀ᶠ y in 𝓝 t, ExpOK (gap k r y) :=
  (cont_gap continuousAt_const continuousAt_const continuousAt_id).eventually
    (isOpen_expOK.mem_nhds h)

private theorem der_branch_self (l : ℕ) (k r : 𝓡) :
    HasDerivAt (fun y => branch l k y r) (k^2 * r * D l (k * r)) r := by
  have hk : HasDerivAt (fun y => k * y) k r := by
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul k
  have hd : HasDerivAt (fun y => gap k y r) (k * r / w (k * r) * k) r :=
    (((der_w _).comp _ hk).sub_const (w (k * r)) : _)
  have he := (hasDerivAt_cexp (gap_ok_self k r)).comp r (h := fun y => gap k y r) hd
  have hj := ((der_j l _).comp r hk).div_const (j l (k * r))
  refine (he.mul hj).congr_deriv ?_
  simp only [Function.comp_apply, gap_self, cexp_zero, div_self (j_ne _ _), one_mul, mul_one]
  rw [mul_right_comm _ (j _ _), mul_div_cancel_right₀ _ (j_ne _ _)]
  ring

theorem der_ratio_self (l : ℕ) (k : 𝓡) (hr : r ≠ 0) :
    HasDerivAt (fun y => ratio l k y r) (P l (k * r) / r) r := by
  simp only [ratio_eq]
  refine ((((hasDerivAt_id' r).div_const r).fun_pow l).mul (der_branch_self l k r)).congr_deriv ?_
  rw [div_self hr, one_pow, one_pow, branch, gap_self, cexp_zero,
    div_self (j_ne _ _), P_eq]
  field_simp

theorem der_ratio_right (l : ℕ) (ht : t ≠ 0) (h : ExpOK (gap k r t)) :
    HasDerivAt (ratio l k r) (-(P l (k * t) / t) * ratio l k r t) t := by
  have hd := der_ratio_self l k ht
  have hn := (ratio_self l k ht).trans_ne one_ne_zero
  have he := (hasDerivAt_const t (ratio l k r t)).div hd hn
  rw [ratio_self l k ht, one_pow, div_one, zero_mul, zero_sub, mul_comm, ← neg_mul] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds ht, gap_ok_right h, gap_ok_left (gap_ok_self k t),
    hd.continuousAt.eventually_ne hn] with y hy h₁ h₂ hn
  exact (eq_div_iff hn).mpr (ratio_mul l hy h₁ h₂)

end

end Bessel

end HarmonicTransfer.Flat

end

end OAI.MathematicalPhysics.NavierStokes
