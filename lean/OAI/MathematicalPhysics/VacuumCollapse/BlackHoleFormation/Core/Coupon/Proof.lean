module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Coupon.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.Cost
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Listen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Coupon: universal prices and angular estimates

Our controls are **not** on the step directly. We read price rate (toll)
and angular velocity (wind), and pay for the *whole orbit*.
This includes both potentially long residence near either pole, and
transit on any scale between the implant disk and the macroscopic chamber.

Let

* `n` be an ordinary positive integer
* `d` the infinitesimal disk radius
* `T = d^(-100*n)` the step, one backward turn (to `-T` from 0)
* `z` height
* `χ` target price rate; write `χ=L^2 d^(2*n)` with `L` unlimited.

(`L` here is a local proof variable, not `Tune.L`.)
Both poles have cap behavior, given via `Rates`, with the following orders on
infinitesimal scales `s ≥ d` (upper bounds unless noted):

* wind in row coordinates scales like `s^(100*n+1)` on scale `s`
* toll deviation from `χ` scales like `s^(2*n)`.

At the local scale `s`, the larger of `d` and the magnitude of row coordinates,
we look for an explicit nonnegative allowance (fare) that

1. covers the toll deviation,
2. also covers worst-case tangential expansion,
3. has small (relative to `χ T`) integral **along every ray**.

Here is how we can afford the transit. Use the potential

    z / (d² + 1 - z²)^(49*n).

Its derivative with respect to `z` is positive, comparable to
`s^(-98*n-2)`. Thus near either pole its slope along the wind is on scale `s^(2*n)`,
since height component of wind has scale `s^(100*n+2)` by tangency
and the row velocity estimate (positive leading term outside polar disks).
Meanwhile tangential expansion rate has smaller scale `s^(100*n)`,
by the cap-scale first derivative estimates. Away from
the poles, slope has a standard positive lower bound and
price deviation and expansion have standard bounds.

Therefore

    fare := χ/10000 + L * slope along wind

covers (1) and (2): when `d/s` is infinitesimal the second term is
strongly positive; otherwise the first dominates even the second.
And (3) is immediate from the size control on the potential itself.

On the south disk, tangential expansion in the forward-*time*
direction (minus wind) is actually negative; this earns the repulsion
term of the coupon.

Organization:

* Design the potential and give deterministic pointwise conditions
  (`Pass`) to make the estimates work.
* Recover normalized height velocity and tangential expansion
  from the rescaled row field.
* Prove that `Rates` gives `Pass`.
* Finish Jacobian estimates with `Pass` and an energy estimate.

See the file defining `Rates` for the interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Coupon

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open _root_.Set _root_.Filter SmoothBranching.Geometry SmoothBranching.Bichar Toll Listen SmoothBranching.Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## A pointwise fare comparison -/

section

/-- Squared scale. -/
def e (d z : ℝ) := d^2 + (1-z^2)

def potential (n : ℕ) (d z : ℝ) := z / e d z ^ (49*n)

def slope (n : ℕ) (d z : ℝ) :=
  (e d z + ↑(49*n) * (2*z^2)) / e d z ^ (49*n+1)

/-- Instantaneous expansion form on tangent vectors for shrinking-time flow. -/
def shape (g : Met) (h : Sheet) (t : ℝ) (x v : V 3) :=
  v ⬝ᵥ fderiv ℝ (wind g h) (t,x) (0,v)

def fare (n : ℕ) (d χ L : ℝ) (g : Met) (h : Sheet) (t : ℝ) (x : V 3) :=
  χ / 10000 + L * (slope n d (x 2) * (actual g h t x).2 2)

/-- Fare pays for price deviation and angular expansion.
Strict height gain outside both caps; forward contraction on the south cap. -/
def Check (n : ℕ) (d χ L : ℝ) (g : Met) (h : Sheet) (t : ℝ) (x v : V 3) : Prop :=
  max (shape g h t x v) (|(actual g h t x).1 - χ|) ≤ fare n d χ L g h t x ∧
  (|x 2| ≤ height d → 0 < (actual g h t x).2 2) ∧
  (x 2 ≤ -height d → rad v = 1 → 50 * d^(100*n) ≤ shape g h t x v)

structure Pass (n : ℕ) (d T χ L : ℝ) (g : Met) (h : Sheet) : Prop where
  small : d ∈ Ioc (0 : ℝ) 1
  period : T = (d^(100*n))⁻¹
  scale : χ = L^2 * d^(2*n)
  high : 20000 ≤ L
  valid : h.Valid g
  cd : ∀ q, rad q.2 = 1 → ContDiffAt ℝ 1 (wind g h) q
  check : ∀ t x v, rad x = 1 → x ⬝ᵥ v = 0 → rad v ≤ 1 → Check n d χ L g h t x v

/-! ## Basic inequalities -/

variable {n : ℕ} {d z : ℝ}

lemma last {x : V 3} (hx : rad x = 1) : |x 2| ≤ 1 :=
  (norm_le_pi_norm x 2).trans ((norm_le_rad x).trans_eq hx)

lemma floor_e (d) (hz : |z| ≤ 1) : d^2 ≤ e d z := by
  refine le_add_of_nonneg_right (sub_nonneg.mpr ?_)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) hz

lemma e_pos (hd : 0 < d) (hz : |z| ≤ 1) : 0 < e d z :=
  (sq_pos_of_pos hd).trans_le (floor_e d hz)

lemma pot_bound (n) (hd : 0 < d) (hz : |z| ≤ 1) :
    |potential n d z| ≤ (d^(2*(49*n)))⁻¹ := by
  rw [potential, abs_div, abs_of_pos (pow_pos (e_pos hd hz) _), ← one_div, pow_mul d]
  exact div_le_div₀ zero_le_one hz (by positivity)
    (pow_le_pow_left₀ (sq_nonneg _) (floor_e d hz) _)

lemma pot_deriv (n) (hd : 0 < d) (hz : |z| ≤ 1) :
    HasDerivAt (potential n d) (slope n d z) z := by
  have he := e_pos hd hz
  have h : HasDerivAt (e d) (-(2*z)) z := by
    unfold e
    simpa using (((hasDerivAt_id' z).pow 2).const_sub 1).const_add (d^2)
  refine ((hasDerivAt_id' z).div (h.pow (49*n)) (pow_ne_zero _ he.ne')).congr_deriv ?_
  rw [slope, Pi.pow_apply]
  generalize 49*n = k
  cases k with
  | zero =>
    simp [he.ne']
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ _ (k+1), pow_succ]
    field_simp
    ring

namespace Pass
variable {T χ L : ℝ} {g : Met} {h : Sheet} (r : Pass n d T χ L g h)
include r

lemma pos : 0 < d := r.small.1
lemma long : 0 < T := r.period.symm ▸ inv_pos.mpr (pow_pos r.pos _)
lemma vol : 0 < L := (by norm_num : (0:ℝ) < 20000).trans_le r.high

lemma scale_turn :
    χ * T = L^2 * (d^(2*(49*n)))⁻¹ := by
  rw [r.scale, r.period, show 100 * n = 2*n + 2*(49*n) by omega, pow_add,
    mul_inv, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ r.pos.ne')]

lemma rich : 1000000 < χ * T := by
  have hz := r.small
  rw [r.scale_turn]
  refine ((by norm_num : (1000000:ℝ) < 20000^2).trans_le
    (pow_le_pow_left₀ (by norm_num) r.high _)).trans_le ?_
  exact le_mul_of_one_le_right (sq_nonneg _)
    (one_le_inv₀ (pow_pos r.pos _) |>.mpr (pow_le_one₀ hz.1.le hz.2))

variable {x : V 3}

lemma height_rate (s : ℝ) (x : V 3) (t : ℝ) :
    HasDerivAt (fun u => h.step g s x u 2) (-(actual g h t (h.step g s x t)).2 2) t :=
  hasDerivAt_pi.mp (rates r.valid s t x).2 2

lemma at_zero (t : ℝ) (hx : rad x = 1) : Check n d χ L g h t x 0 :=
  r.check _ _ _ hx (dotProduct_zero _) (by rw [rad_zero]; exact zero_le_one)

lemma rise (t x) (hx : rad x = 1) (hm : x 2 ∈ Icc (-height d) (height d)) :
    0 < (actual g h t x).2 2 :=
  (r.at_zero t hx).2.1 (abs_le.mpr hm)

/-- The southern cap traps rays in forward time. -/
lemma stays [Sheet.RayAPI] (hx : rad x = 1) (hs : x 2 ≤ -height d) {s t : ℝ} (hst : s ≤ t) :
    h.step g s x t 2 ≤ -height d := by
  refine image_le_of_deriv_right_lt_deriv_boundary (b := t)
    (fun u _ => (r.height_rate s x u).continuousAt.continuousWithinAt)
    (fun u _ => (r.height_rate s x u).hasDerivWithinAt)
    ?_ (fun u => hasDerivAt_const u _) ?_ ⟨hst, le_rfl⟩
  · rwa [r.valid.raw.step_self, angle_eq hx]
  intro u _ e
  refine neg_lt_zero.mpr (r.rise _ _ (h.rad_step ..) ?_)
  rw [e]
  have h := Real.sqrt_nonneg (1-d^2)
  exact ⟨le_rfl, (neg_nonpos.mpr h).trans h⟩

/-- Primitive for accumulated fare along any backward ray.
 Its total change stays below `χ T / 5000`. -/
lemma primitive (x : V 3) :
    ∃ f : ℝ → ℝ, (∀ t, HasDerivAt f (fare n d χ L g h t (h.step g 0 x t)) t) ∧
      f 0 - f (-T) ≤ χ * T / 5000 := by
  let p := potential n d
  have le (t) := last (h.rad_step g 0 x t)
  refine ⟨fun t => χ / 10000 * t - L * p (h.step g 0 x t 2), fun t => ?_, ?_⟩
  · have hh := (pot_deriv n r.pos (le t)).comp t (r.height_rate 0 x t)
    simpa only [mul_one, mul_neg, sub_neg_eq_add] using!
      (((hasDerivAt_id' t).const_mul (χ / 10000)).sub (hh.const_mul L))
  have hi (t) : |L * p (h.step g 0 x t 2)| ≤ χ * T / 20000 := by
    rw [abs_mul, abs_of_pos r.vol, r.scale_turn, mul_div_right_comm]
    refine mul_le_mul ?_ (pot_bound n r.pos (le t)) (abs_nonneg _) (by positivity)
    rw [sq, le_div_iff₀ (by norm_num : (0:ℝ) < 20000)]
    exact mul_le_mul_of_nonneg_left r.high r.vol.le
  rarith [(abs_le.mp (hi 0)).1, (abs_le.mp (hi (-T))).2]

omit r in
lemma compare {f f' c c' : ℝ → ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hc : ∀ u, HasDerivAt c (c' u) u)
    (h : ∀ u, |c' u| ≤ f' u) {a b} (hab : a ≤ b) :
    |c b - c a| ≤ f b - f a :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary (b := b)
    (fun u _ => ((hc u).sub_const (c a)).continuousAt.continuousWithinAt)
    (fun u _ => ((hc u).sub_const (c a)).hasDerivWithinAt)
    (by rw [sub_self, sub_self, norm_zero]) (fun u => (hf u).sub_const (f a))
    (fun u _ => h u) ⟨hab, le_rfl⟩

lemma price [Sheet.RayAPI] (hx : rad x = 1) :
    cost g h 0 (-T) x ∈ Ioo (0.9 * (χ * T)) (1.1 * (χ * T)) := by
  obtain ⟨f, df, hi⟩ := r.primitive x
  have hi' := (compare df (fun t =>
    (rates r.valid 0 t x).1.add ((hasDerivAt_id' t).const_mul χ))
    (fun t => by
      rw [mul_one, neg_add_eq_sub, abs_sub_comm]
      exact (le_max_right ..).trans (r.at_zero t (h.rad_step ..)).1)
    (neg_nonpos.mpr r.long.le)).trans hi
  rw [Pi.add_apply, Pi.add_apply, cost_self r.valid _ hx] at hi'
  obtain ⟨hl, hu⟩ := abs_le.mp hi'
  rw [show (0.9:ℝ) = 9/10 by norm_num, show (1.1:ℝ) = 11/10 by norm_num]
  exact ⟨by rarith [r.rich, hu], by rarith [r.rich, hl]⟩

end Pass

end

/-! ## Tangential expansion read from the cap fields -/

section

variable {g : Met} {h : Sheet}

lemma split (x v : V 3) :
    x ⬝ᵥ v = row x ⬝ᵥ row v + x 2 * v 2 := Fin.sum_univ_castSucc _

lemma wind_eq (t) {x} (hx : rad x = 1) :
    wind g h (t,x) = (actual g h t x).2 := by rw [wind, angle_eq hx]

lemma wind_tan (hv : h.Valid g) (t) {x} (hx : rad x = 1) : x ⬝ᵥ wind g h (t,x) = 0 := by
  have a := actual_perp hv t x
  rw [angle_eq hx] at a
  rwa [wind_eq _ hx]

abbrev jet (g : Met) (h : Sheet) (t : ℝ) (x v : V 3) :=
  fderiv ℝ (wind g h) (t,x) (0,v)

/-- A sphere path with prescribed tangent. -/
lemma spherical {x v : V 3} (hx : rad x = 1) (ht : x ⬝ᵥ v = 0) :
    ∃ f : ℝ → V 3, f 0 = x ∧ (∀ u, rad (f u) = 1) ∧ HasDerivAt f v 0 := by
  let a (u : ℝ) := x + u • v
  have az : a 0 = x := by unfold a; rw [zero_smul, add_zero]
  have da : HasDerivAt a v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hn : a 0 ≠ 0 := rad_pos_iff.mp (by rw [az, hx]; exact zero_lt_one)
  refine ⟨angle ∘ a, ?_, fun _ => rad_angle _, ?_⟩
  · exact (congrArg angle az).trans (angle_eq hx)
  · refine ((contDiffAt_angle hn).differentiableAt_one.hasFDerivAt.comp_hasDerivAt _
      da).congr_deriv ?_
    rw [fderiv_angle hn, az, angle_eq hx, hx, ht, zero_smul, sub_zero, inv_one, one_smul]

variable {p : Bool} {s t : ℝ} {x v : V 3} {y : V 2}

/-- Two equations determine the jet: tangency, and differentiating the
rescaled row velocity in cap coordinates. -/
lemma jet_eq (hv : h.Valid g) (hc : ContDiffAt ℝ 1 (wind g h) (t,x))
    (hs : 0 < s) (hx : rad x = 1) (ht : x ⬝ᵥ v = 0)
    (hm : 0 < mark p * x 2) (he : s • y = row x)
    {n χ} (hz : ContDiffAt ℝ 1 (zoom n χ g h p s t) y) :
    let j := jet g h t x v
    let M := fderiv ℝ (fun z => (zoom n χ g h p s t z).2) y
    v ⬝ᵥ (actual g h t x).2 + x ⬝ᵥ j = 0 ∧ row j = s^(100*n) • M (row v) := by
  intro j M
  obtain ⟨f, rfl, hu, df⟩ := spherical hx ht
  have dj : HasDerivAt (wind g h ∘ (fun u => (t, f u))) j 0 :=
    hc.differentiableAt_one.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const ..).prodMk df)
  constructor
  · rw [← wind_eq t hx]
    exact (df.dotProduct dj).unique ((hasDerivAt_const ..).congr_of_eventuallyEq
      (.of_forall fun u => wind_tan hv t (hu u)))
  let Y u := s⁻¹ • row (f u)
  have yz : Y 0 = y := by unfold Y; rw [← he, inv_smul_smul₀ hs.ne']
  have dz : HasFDerivAt (fun z => (zoom n χ g h p s t z).2) M (Y 0) :=
    yz.symm ▸ hz.snd.differentiableAt_one.hasFDerivAt
  have dy : HasDerivAt Y (s⁻¹ • row v) 0 :=
    (row.hasFDerivAt.comp_hasDerivAt _ df).const_smul s⁻¹
  have dc := (dz.comp_hasDerivAt _ dy).const_smul (s^(100*n+1))
  rw [map_smul, ← mul_smul, pow_succ, mul_inv_cancel_right₀ hs.ne'] at dc
  refine (row.hasFDerivAt.comp_hasDerivAt _ dj).unique (dc.congr_of_eventuallyEq ?_)
  have hz : ContinuousAt (fun u => mark p * f u 2) 0 :=
    continuousAt_const.mul (continuousAt_pi.mp df.continuousAt 2)
  filter_upwards [hz.eventually (le_mem_nhds hm)] with u hm
  rw [Pi.smul_apply, ← pow_succ]
  simp only [Function.comp_apply, Y, zoom, smul_inv_smul₀ hs.ne', capP_row _ (hu u) hm,
    wind_eq _ (hu u), smul_inv_smul₀ (pow_ne_zero _ hs.ne')]

def vert (z : ℝ) (y w : V 2) := -(y ⬝ᵥ w) / z

def form (s z : ℝ) (y w : V 2) (M : V 2 →L[ℝ] V 2) (v : V 3) :=
  let u := row v
  u ⬝ᵥ M u - v 2 * (s * (u ⬝ᵥ w + v 2 * s * vert z y w + y ⬝ᵥ M u) / z)

lemma algebra {a : V 3} {w : V 2} {M : V 2 →L[ℝ] V 2} {j : V 3} {k : ℕ}
    (ha : x ⬝ᵥ a = 0) (hj : v ⬝ᵥ a + x ⬝ᵥ j = 0)
    (hy : s • y = row x) (hw : row a = s^(k+1) • w) (hm : row j = s^k • M (row v))
    (hs : s ≠ 0) (hn : x 2 ≠ 0) :
    a 2 / s^(k+2) = vert (x 2) y w ∧
    (v ⬝ᵥ j) / s^k = form s (x 2) y w M v := by
  rw [split, hw, ← hy, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, pow_succ] at ha
  have ha' : a 2 = vert (x 2) y w * s^(k+2) := by
    rw [vert, div_mul_eq_mul_div, eq_div_iff hn, pow_add]
    linear_combination ha
  refine ⟨(div_eq_iff (pow_ne_zero _ hs)).mpr ha', ?_⟩
  rw [split, split x, ha', hw, hm, ← hy, pow_add, pow_succ, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hj
  rw [split, hm, dotProduct_smul, smul_eq_mul, form]
  rw [div_eq_iff (pow_ne_zero _ hs), sub_mul, mul_comm (row v ⬝ᵥ M (row v)),
    sub_eq_add_neg, add_right_inj, mul_div_assoc', div_mul_eq_mul_div,
    ← neg_div, eq_div_iff hn]
  linear_combination v 2 * hj

lemma readout (hv : h.Valid g) (hc : ContDiffAt ℝ 1 (wind g h) (t,x))
    (hs : 0 < s) (hx : rad x = 1) (ht : x ⬝ᵥ v = 0)
    (hm : 0 < mark p * x 2) (he : s • y = row x)
    {n χ} (hz : ContDiffAt ℝ 1 (zoom n χ g h p s t) y) :
    let f := zoom n χ g h p s t
    let w := (f y).2
    ((actual g h t x).1 - χ) / s^(2*n) = (f y).1 ∧
    (actual g h t x).2 2 / s^(100*n+2) = vert (x 2) y w ∧
    shape g h t x v / s^(100*n) = form s (x 2) y w (fderiv ℝ (fun z => (f z).2) y) v := by
  have ha := actual_perp hv t x
  rw [angle_eq hx] at ha
  obtain ⟨hj, hw⟩ := jet_eq hv hc hs hx ht hm he hz
  intro f w
  have ec : capP p (s • y) = x := by rw [he, capP_row _ hx hm.le]
  refine ⟨?_, algebra ha hj he ?_ hw hs.ne' (right_ne_zero_of_mul hm.ne')⟩
  · simp only [f, zoom, ec, smul_eq_mul, div_eq_inv_mul]
  · simp only [w, f, zoom, ec, smul_inv_smul₀ (pow_ne_zero _ hs.ne')]

lemma near_dot {j} {a b : Hy (V j)} {a₀ b₀ : V j}
    (ha : Near (𝓝 a₀) a) (hb : Near (𝓝 b₀) b) : Near (𝓝 (a₀ ⬝ᵥ b₀)) (a ⬝ᵥ b) :=
  ha.tendsto.dotProduct hb.tendsto

/-- At a cap scale, read normalized limits from the local profiles.
Tangential expansion is read using only the C¹ convergence
of rescaled *row* velocity. -/
lemma Rates.observe
    {n} {d T χ s t : Hy ℝ} {g : Hy Met} {h : Hy Sheet}
    (r : Rates n d T χ g h)
    {x v : Hy (V 3)} {y : Hy (V 2)} {v₀ y₀}
    (hs : Near (𝓝[>] 0) s)
    (hx : Ev (rad x = 1)) (ht : Ev (x ⬝ᵥ v = 0))
    (hz : Near (𝓝 (mark p)) (x 2))
    (hv : Near (𝓝 v₀) v) (hy : Near (𝓝 y₀) y)
    (he : Ev (s • y = row x))
    {f} (hf : TendsCAt 1 uf (fun _ => zoom n χ g h p s t) f y₀) :
    Near (𝓝 (f y₀).1) (((actual g h t x).1 - χ) / s^(2*n)) ∧
    Near (𝓝 (-mark p * (y₀ ⬝ᵥ (f y₀).2))) ((actual g h t x).2 2 / s^(100*n+2)) ∧
    Near (𝓝 (row v₀ ⬝ᵥ fderiv ℝ (fun z => (f z).2) y₀ (row v₀)))
      (shape g h t x v / s^(100*n)) := by
  have pos := ((Near.const (mark p)).mul hz).ev_pos (by rw [mark_mul]; exact zero_lt_one)
  let F : Hy _ := zoom n χ g h p s t
  let M : Hy _ := fderiv ℝ (fun z => (F z).2) y
  have e : Ev (((actual g h t x).1 - χ) / s^(2*n) = (F y).1 ∧
      (actual g h t x).2 2 / s^(100*n+2) = vert (x 2) y (F y).2 ∧
      shape g h t x v / s^(100*n) = form s (x 2) y (F y).2 M v) := by
    filter_upwards [r.valid, r.cd, hs.mem_of_within, hx, ht, pos, he,
      hf.ev_contDiffAt hy (by decide)] with _ h c hs hx ht hm he hc
    exact readout h (c _ hx) hs hx ht hm he hc
  have hw := (hf.near hy).snd
  have hn : mark p ≠ 0 := by cases p <;> simp
  have hz' := (near_dot hy hw).neg.div hz hn
  refine ⟨(hf.near hy).fst.congr (e.mono fun e => e.1.symm), ?_, ?_⟩
  · rw [show ∀ z, -mark p * z = -z / mark p by cases p <;> simp]
    exact hz'.congr (e.mono fun e => e.2.1.symm)
  have ha := hv.map_nhds row.continuous.continuousAt
  have hd := ((hf.snd.fderiv_right (m := 0) (by simp)).near hy).clm_apply ha
  have c := ((near_dot ha hw).add (((hv.apply 2).mul hs.of_within).mul hz')).add (near_dot hy hd)
  have b := (near_dot ha hd).sub ((hv.apply 2).mul ((hs.of_within.mul c).div hz hn))
  rw [zero_mul, zero_div, mul_zero, sub_zero] at b
  exact b.congr (e.mono fun e => e.2.2.symm)

end

/-! ## Local fare comparison via all-scale caps -/

section

def volume (n : ℕ) (d χ : ℝ) := √ (χ / d^(2*n))

lemma volume_id {n : ℕ} {d χ : ℝ} (hd : 0 < d) (h : 0 ≤ χ / d^(2*n)) :
    χ = volume n d χ ^ 2 * d^(2*n) := by
  rw [volume, Real.sq_sqrt h, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]

lemma radius {x : V 3} (hx : rad x = 1) :
    rad (row x) ^ 2 + x 2 ^ 2 = 1 := by rw [rad_sq, ← Toll.square, rad_eq_one.mp hx]

lemma ratio_id {d s : ℝ} {x : V 3} {y : V 2}
    (hs : 0 < s) (hx : rad x = 1) (he : s • y = row x) :
    e d (x 2) / s^2 = (d/s)^2 + rad y ^ 2 := by
  rw [e, add_div, ← radius hx, add_sub_cancel_right,
    ← he, rad_smul, abs_of_pos hs, div_pow, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')]

lemma outer_id {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) {x : V 3} (hx : rad x = 1) :
    |x 2| ≤ height d ↔ d ≤ rad (row x) := by
  rw [height, Real.le_sqrt (abs_nonneg _)
    (sub_nonneg.mpr (pow_le_one₀ hd.1.le hd.2)), sq_abs,
    le_sub_comm, ← radius hx, add_sub_cancel_right, sq_le_sq₀ hd.1.le (rad_nonneg _)]

lemma inner_le {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) {x : V 3} (hx : rad x = 1)
    (hy : x 2 ≤ -height d) : rad (row x) ≤ d := by
  have h : height d ≤ |x 2| := (show height d ≤ -x 2 from by rarith [hy]).trans (neg_le_abs _)
  rw [height, Real.sqrt_le_iff, sq_abs, sub_le_comm, ← radius hx, add_sub_cancel_right] at h
  exact le_of_sq_le_sq h.2 hd.1.le

lemma slope_id (n) (d z w) {s} (hs : 0 < s) :
    slope n d z * w / s^(2*n) =
      (e d z + ↑(49*n) * (2*z^2)) / (e d z / s^2)^(49*n+1) * (w / s^(100*n+2)) := by
  rw [slope, div_pow, div_div_eq_mul_div, mul_div_right_comm _ _ (e d z ^ _),
    show 100*n+2 = 2*(49*n+1) + 2*n by omega, pow_add s, pow_mul s 2 (49*n+1),
    mul_assoc, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ (sq_pos_of_pos hs).ne'),
    mul_div_assoc]

lemma funds {a b c : Hy ℝ} {a₀ b₀} (ha : Near (𝓝 a₀) a) (hb : Near (𝓝 b₀) b)
    (hc : Near atTop c) : Ev (max a |b| ≤ c) := by
  have h := ha.max (show Near (𝓝 |b₀|) |b| from hb.norm)
  filter_upwards [h.ev_lt (.const _) (lt_add_one _), near_atTop.mp hc _] with _ hi hj
    using hi.le.trans hj

lemma rad2 {m} (hm : m ≤ 4) (x : V m) : rad x ≤ 2 * ‖x‖ := by
  refine (rad_le x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,
    (Nat.cast_le.mpr hm).trans (by norm_num)⟩)

lemma strong {u : V 2} (hu : rad u = 1) {M : V 2 →L[ℝ] V 2}
    (hm : dist M ((100:ℝ) • ContinuousLinearMap.id ℝ (V 2)) < 1) :
    50 < u ⬝ᵥ M u := by
  let I := (100:ℝ) • ContinuousLinearMap.id ℝ (V 2)
  have hn : ‖(I-M) u‖ ≤ 1 :=
    (ContinuousLinearMap.le_opNorm ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (by rw [← dist_eq_norm, dist_comm]; exact hm.le)).trans
        ((norm_le_rad u).trans_eq hu))
  have h := (dotProduct_le u ((I-M) u)).trans (mul_le_mul hu.le
    (rad2 (by decide) _) (rad_nonneg _) zero_le_one)
  change (u ⬝ᵥ ((100:ℝ) • u - M u)) ≤ _ at h
  rw [dotProduct_sub, dotProduct_smul, rad_eq_one.mp hu, smul_eq_mul] at h
  rarith [h, hn]

namespace Rates
open SmoothBranching.Ultra.Extensions

variable {n : ℕ} {d T χ : Hy ℝ} {g : Hy Met} {h : Hy Sheet} (r : Rates n d T χ g h)
local notation "L" => volume n d χ

include r

lemma pos_d : Ev (0 < d) := r.tiny.mem_of_within
lemma small : Ev (d ∈ Ioc (0:ℝ) 1) := r.tiny.mem (Ioc_mem_nhdsGT zero_lt_one)
lemma scale : Ev (χ = L^2 * d^(2*n)) := by
  filter_upwards [r.pos_d, near_atTop.mp r.high 0] with _ hd h using volume_id hd h
lemma amplitude : Near atTop L := r.high.map Real.tendsto_sqrt_atTop

lemma latitude : Near (𝓝 1) (height d) := by
  have y := (Near.const (1:ℝ)).sub (r.tiny.of_within.pow 2)
  have z := y.tendsto.sqrt
  rw [zero_pow (by decide), sub_zero, Real.sqrt_one] at z
  exact z

lemma pocket : Ev (0 ≤ χ / 10000) := by
  filter_upwards [r.scale, r.pos_d] with _ e hd
  rw [e]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hd.le _)) (by norm_num)

/-- At ordinary latitudes the vertical drift term makes the fare unlimited. -/
lemma away {x v : Hy (V 3)} {x₀}
    (hx : Ev (rad x = 1)) (hv : Ev (rad v ≤ 1)) (hn : Near (𝓝 x₀) x)
    (hb : |x₀ 2| < 1) (t : Hy ℝ) :
    Ev (Check n d χ L g h t x v) := by
  obtain ⟨⟨c, hc, rise⟩, ⟨a, toll⟩, ⟨b, jet⟩⟩ := r.belt (t,x) x₀ hx hn hb
  have z := hn.apply 2
  have E := (r.tiny.of_within.pow 2).add ((Near.const (1:ℝ)).sub (z.pow 2))
  rw [zero_pow (by decide), zero_add] at E
  have pos : 0 < 1 - (x₀ 2)^2 := by
    rw [sub_pos, ← sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) hb (by decide)
  have S := (E.add ((Near.const (↑(49*n):ℝ)).mul
    ((Near.const 2).mul (z.pow 2)))).div (E.pow (49*n+1)) (pow_pos pos _).ne'
  have hS : 0 < (1 - (x₀ 2)^2 + ↑(49*n)*(2*(x₀ 2)^2)) / (1 - (x₀ 2)^2)^(49*n+1) :=
    div_pos (add_pos_of_pos_of_nonneg pos (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (sq_nonneg _)))) (pow_pos pos _)
  have big : Near atTop (L * (slope n d (x 2) * c)) :=
    r.amplitude.tendsto.atTop_mul_pos (mul_pos hS hc) (S.mul (.const c)).tendsto
  filter_upwards [rise, toll, jet, hv, near_atTop.mp big (max (2*b) a), S.ev_pos hS,
    r.latitude.neg.ev_lt z (abs_lt.mp hb).1, r.pocket] with i hi ht hj hv hL hs h fee
  refine ⟨?_, fun _ => hc.trans_le hi, fun h' => (h.not_ge h').elim⟩
  refine le_trans ?_ (hL.trans ?_)
  · apply max_le_max _ ht
    refine (dotProduct_le ..).trans ((mul_le_of_le_one_left (rad_nonneg _) hv).trans ?_)
    refine (rad2 (by decide) _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (ContinuousLinearMap.le_opNorm ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans hj)
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact (norm_le_rad v).trans hv
  · exact le_add_of_nonneg_of_le fee (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hi hs.le) (Real.sqrt_nonneg _))

/-- Near pole, blow up at `s` at least as large as the implant scale `d`.
If `d/s` is infinitesimal, we rely on transit (positive normalized wind).
Otherwise we have ample base charge to absorb even negative drift. -/
lemma big {p} {s t : Hy ℝ} {x : Hy (V 3)} {α C Z : ℝ}
    (hs : Ev (0 < s)) (ha : Near (𝓝 α) (d/s))
    (hz : Near (𝓝 (mark p)) (x 2))
    (he : Near (𝓝 C) (e d (x 2) / s^2)) (hc : 0 < C)
    (hw : Near (𝓝 Z) ((actual g h t x).2 2 / s^(100*n+2)))
    (hor : 0 < α ∨ 0 < Z) :
    Near atTop (fare n d χ L g h t x / s^(2*n)) := by
  have hnum := ((r.tiny.of_within.pow 2).add ((Near.const (1:ℝ)).sub (hz.pow 2))).add
    ((Near.const (↑(49*n):ℝ)).mul ((Near.const 2).mul (hz.pow 2)))
  rw [mark_sq, mul_one, sub_self, zero_pow (by decide), zero_add, zero_add] at hnum
  let A := (↑(49*n):ℝ) * 2 / C^(49*n+1)
  have pos : 0 < A := div_pos (mul_pos
    (Nat.cast_pos.mpr (Nat.mul_pos (by decide) r.pos)) (by norm_num)) (pow_pos hc _)
  have hslope : Near (𝓝 (A * Z))
      (slope n d (x 2) * (actual g h t x).2 2 / s^(2*n)) :=
    ((hnum.div (he.pow _) (pow_pos hc _).ne').mul hw).congr (hs.mono fun hs =>
      (slope_id _ _ _ _ hs).symm)
  rcases hor with ho | ho
  · have ha' : Near atTop (L * ((d/s)^(2*n) / 10000)) :=
      r.amplitude.tendsto.atTop_mul_pos (div_pos (pow_pos ho _) (by norm_num))
        ((ha.pow (2*n)).tendsto.div_const 10000)
    refine (r.amplitude.tendsto.atTop_mul_atTop₀
      (ha'.tendsto.atTop_add hslope.tendsto)).congr' ?_
    filter_upwards [r.scale] with _ h
    rw [fare, add_div, mul_add, div_pow]
    generalize L = l at h ⊢
    rw [h]
    ring
  · refine tendsto_atTop_mono' _ ?_
      (r.amplitude.tendsto.atTop_mul_pos (mul_pos pos ho) hslope.tendsto)
    filter_upwards [r.pocket, hs] with _ h hs
    rw [fare, add_div, mul_div_assoc L]
    exact le_add_of_nonneg_left (div_nonneg h (pow_nonneg hs.le _))

omit r in
lemma unit_row {p} {x v : V 3} (hrow : row x = 0) (hz : x 2 = mark p)
    (ht : x ⬝ᵥ v = 0) (hv : rad v = 1) : rad (row v) = 1 := by
  rw [split, hrow, zero_dotProduct, zero_add, hz] at ht
  have h : v 2 = 0 := (mul_eq_zero.mp ht).resolve_left (by cases p <;> simp)
  rw [rad_eq_one, Toll.square, h, sq, mul_zero, add_zero] at hv
  exact rad_eq_one.mpr hv

lemma pole {x v : Hy (V 3)} {x₀ v₀ p} (hx : Ev (rad x = 1)) (ht : Ev (x ⬝ᵥ v = 0))
    (hn : Near (𝓝 x₀) x) (hz : x₀ 2 = mark p) (hv : Near (𝓝 v₀) v)
    (t : Hy ℝ) :
    Ev (Check n d χ L g h t x v) := by
  have hx₀ := (hn.map_nhds continuous_rad.continuousAt).eq_of_const hx
  have ht₀ := (near_dot hn hv).eq_of_const ht
  have hm : Near (𝓝 (mark p)) (x 2) := hz ▸ hn.apply 2
  have hy : rad (row x₀) = 0 := by
    have e := radius hx₀
    rw [hz, mark_sq, add_eq_right, sq_eq_zero_iff] at e
    exact e
  -- Choose the scale and limiting cap coordinates.
  let s : Hy ℝ := max d (rad (row x))
  let y : Hy (V 2) := s⁻¹ • row x
  have hs : Ev (0 < s) := r.pos_d.mono fun h => h.trans_le (le_max_left ..)
  have he : Ev (s • y = row x) := hs.mono fun h => smul_inv_smul₀ h.ne' _
  have hn' : Near (𝓝[>] 0) s := by
    have h := r.tiny.of_within.max
      ((hn.map_nhds row.continuous.continuousAt).map_nhds continuous_rad.continuousAt)
    rw [hy, max_self] at h
    exact h.within hs
  have er : Ev (rad y = rad (row x) / s) :=
    hs.mono fun h => by rw [rad_smul, abs_of_pos (inv_pos.mpr h), div_eq_inv_mul]
  obtain ⟨α, ha, hα⟩ := isCompact_Icc.exists_near
    (show Ev (d/s ∈ Icc (0:ℝ) 1) from
      (r.pos_d.and hs).mono fun ⟨hd, hs⟩ =>
        ⟨(div_pos hd hs).le, (div_le_one hs).mpr (le_max_left ..)⟩)
  obtain ⟨y₀, hy₀, hy'⟩ := (isCompact_rad_le 1).exists_near
    ((er.and hs).mono fun ⟨h, hs⟩ => h.trans_le ((div_le_one hs).mpr (le_max_right ..)))
  have hr := hy'.map_nhds continuous_rad.continuousAt
  have outer (h : Ev (d ≤ rad (row x))) : rad y₀ = 1 := by
    apply hr.eq_of_const
    filter_upwards [er, hs, h] with _ er hs h
    rw [er, div_eq_one_iff_eq hs.ne']
    exact (max_eq_right h).symm
  have inner (h : Ev (s = d)) : α = 1 := by
    apply hα.eq_of_const
    filter_upwards [hs, h] with _ hs h using (div_eq_one_iff_eq hs.ne').mpr h.symm
  have hor : 0 < α ∨ rad y₀ = 1 := by
    rcases ev_or.mp (show Ev (rad (row x) ≤ d ∨ d ≤ rad (row x)) from
      .of_forall (le_total ..)) with h | h
    · left; rw [inner (h.mono fun h => max_eq_left h)]; exact zero_lt_one
    · right; exact outer h
  -- Read the cap profiles.
  obtain ⟨f, hf, hi, hsouth⟩ := r.cap p s t α hn' (.of_forall (le_max_left ..)) ha hα
  obtain ⟨price, wind, shape₀⟩ := r.observe hn' hx ht hm hv hy' he (hf y₀ trivial)
  have pos (hu : rad y₀ = 1) : 0 < -mark p * (y₀ ⬝ᵥ (f y₀).2) := by
    rw [neg_mul]; exact neg_pos.mpr (hi y₀ hu)
  refine ev_and.mpr ⟨?_, ev_and.mpr ⟨ev_imp.mpr ?_, ev_imp.mpr ?_⟩⟩
  · -- Fare dominated at normalized scale.
    have en : Near (𝓝 (α^2 + rad y₀ ^ 2)) (e d (x 2) / s^2) := by
      refine ((hα.pow 2).add (hr.pow 2)).congr ?_
      filter_upwards [hs, hx, he] with _ hs hx he using (ratio_id hs hx he).symm
    have ep : 0 < α^2 + rad y₀ ^ 2 := by
      rcases hor with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (h.symm ▸ zero_lt_one))
    have b := r.big hs hα hm en ep wind (hor.imp_right pos)
    have b' := funds (shape₀.mul (hn'.of_within.pow (98*n))) price b
    filter_upwards [hs, b'] with i hs b'
    rw [show 100*n = 2*n + 98*n by omega, pow_add, ← div_div] at b'
    have hp := pow_pos hs (2*n)
    rw [div_mul_cancel₀ _ (pow_pos hs _).ne', abs_div, abs_of_pos hp, max_div_div_right hp.le,
      div_le_div_iff_of_pos_right hp] at b'
    exact b'
  · -- Latitude increases in backward time outside caps.
    intro b
    have hu := outer (by
      filter_upwards [b, hx, r.small] with _ b hx hd using (outer_id hd hx).mp b)
    filter_upwards [wind.ev_pos (pos hu), hs] with _ h hs
    exact (div_pos_iff_of_pos_right (pow_pos hs _)).mp h
  · -- South contraction.
    intro b
    refine ev_imp.mpr fun unit => ?_
    have hsd : Ev (s = d) := by
      filter_upwards [b, hx, r.small] with _ b hx hd using max_eq_left (inner_le hd hx b)
    have hp : p = false := by
      have hh := hm.le r.latitude.neg b
      cases p
      · rfl
      · rw [mark_true] at hh
        exact False.elim ((by norm_num : ¬(1:ℝ) ≤ -1) hh)
    have hu := unit_row (rad_eq_zero.mp hy) hz ht₀
      ((hv.map_nhds continuous_rad.continuousAt).eq_of_const unit)
    have high := (Near.const 50).ev_lt shape₀
      (strong hu (hsouth (inner hsd) hp _ hy₀))
    filter_upwards [high, hs, hsd] with _ high hs h
    rw [← h]
    exact ((lt_div_iff₀ (pow_pos hs _)).mp high).le

lemma pass : Ev (∃ l, Pass n d T χ l g h) := by
  have hc : Ev (∀ t x v, rad x = 1 → x ⬝ᵥ v = 0 → rad v ≤ 1 →
      Check n d χ L g h t x v) := by
    refine ev_forall.mpr fun t => ev_forall.mpr fun x => ev_forall.mpr fun v =>
      ev_imp.mpr fun hx => ev_imp.mpr fun ht => ev_imp.mpr fun hv => ?_
    obtain ⟨x₀, hx₀, hn⟩ := (isCompact_rad_eq 1).exists_near hx
    rcases (last hx₀).lt_or_eq with h | h
    · exact r.away hx hv hn h t
    · obtain ⟨p, hp⟩ : ∃ p, x₀ 2 = mark p :=
        (abs_eq zero_le_one |>.mp h).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
      obtain ⟨_, _, hv⟩ := (isCompact_rad_le 1).exists_near hv
      exact r.pole hx ht hn hp hv t
  filter_upwards [r.small, r.period, r.scale, near_atTop.mp r.amplitude 20000, r.valid, r.cd, hc]
    with _ a b c d e f g using ⟨_, a, b, c, d, e, f, g⟩

end Rates
end

section

/-! ## Jacobian estimate

Use Euclidean energy to get a *signed* estimate in terms
of quadratic expansion on the tangent space. (Unlike
`Toll.jac_bound` in max norm, this can give contraction.) -/

lemma signed {f f' : ℝ → ℝ} {s t : ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u)
    (h : ∀ u ∈ uIcc s t, (t-s)*f' u ≤ 0) : f t ≤ f s := by
  obtain ⟨u, hu, he⟩ := domain_mvt
    (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt)
    (convex_Icc ..) (left_mem_uIcc (a := s) (b := t)) right_mem_uIcc
  rw [← sub_nonpos, he]
  exact h u ((convex_Icc ..).segment_subset left_mem_uIcc right_mem_uIcc hu)

lemma energy {v a : ℝ → V 3} {F f : ℝ → ℝ} {s t : ℝ}
    (dv : ∀ u, HasDerivAt v (-(a u)) u)
    (dF : ∀ u, HasDerivAt F (f u) u)
    (cost : ∀ u ∈ uIcc s t,
      0 ≤ (t-s)*(f u * rad (v u)^2 + v u ⬝ᵥ a u)) :
    rad (v t) ≤ Real.exp (F t - F s) * rad (v s) := by
  let loss u := f u * rad (v u)^2 + v u ⬝ᵥ a u
  let weight u := Real.exp (2*(F t - F u))
  have de (u) : HasDerivAt (fun y => weight y * rad (v y)^2)
      (-(weight u * 2 * loss u)) u := by
    simp_rw [rad_sq]
    refine ((((dF u).const_sub (F t)).const_mul 2).exp.mul
      ((dv u).dotProduct (dv u))).congr_deriv ?_
    rw [neg_dotProduct, dotProduct_neg, dotProduct_comm (a u)]
    unfold weight loss
    rw [rad_sq]
    ring
  have c : ∀ u ∈ uIcc s t, (t-s) * -(weight u * 2 * loss u) ≤ 0 := by
    intro u hu
    rw [mul_neg, neg_nonpos, mul_left_comm]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by norm_num)) (cost u hu)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (rad_nonneg _))
  rw [mul_pow]
  simpa only [weight, sub_self, mul_zero, Real.exp_zero, one_mul, Real.exp_nat_mul,
    Real.exp_add, two_mul, sq] using signed de c

variable {g : Met} {h : Sheet} {x : V 3}

lemma scale_shape (t : ℝ) (x v : V 3) (a : ℝ) :
    shape g h t x (a • v) = a^2 * shape g h t x v := by
  rw [shape, show ((0, a • v) : ℝ × V 3) = a • (0,v) by simp, map_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]
  rfl

lemma pay {t f a : ℝ} {v} (ht : x ⬝ᵥ v = 0)
    (cost : ∀ w, x ⬝ᵥ w = 0 → rad w = 1 →
      0 ≤ a * (f + shape g h t x w)) :
    0 ≤ a * (f * rad v ^ 2 + shape g h t x v) := by
  by_cases hz : v = 0
  · simp [hz, shape]
  have he := scale_shape (g := g) (h := h) t x (dir v) (rad v)
  rw [rad_smul_dir] at he
  rw [he, mul_comm f, ← mul_add, mul_left_comm]
  exact mul_nonneg (sq_nonneg _) (cost _ (by rw [dir, dotProduct_smul, ht, smul_zero]) (rad_dir hz))

variable [Sheet.RayAPI]

lemma jac_tan (hv : h.Valid g) (hx : rad x = 1) (s t : ℝ) (v : V 3) :
    h.step g s x t ⬝ᵥ h.jac g s x t v = 0 := by
  let φ := fun y => h.step g s y t
  have da := (contDiff_sq_rad.differentiable (by simp : (1:ℕ∞ω) ≠ 0) (φ x)).hasFDerivAt
  have dφ : HasFDerivAt φ (h.jac g s x t) x := (hv.raw.diff_step s hx t).hasFDerivAt
  have z : (fun y => rad y ^ 2) ∘ φ = fun _ => 1 := by
    funext y
    simp only [φ, Function.comp_apply, Sheet.rad_step, one_pow]
  have k := da.comp x dφ
  rw [z] at k
  have e := DFunLike.congr_fun (k.unique (hasFDerivAt_const ..)) v
  rw [ContinuousLinearMap.comp_apply, fderiv_sq_rad, zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

lemma jac_signed (hv : h.Valid g) (hx : rad x = 1) {s t : ℝ}
    (hc : ∀ q, rad q.2 = 1 → ContDiffAt ℝ 1 (wind g h) q)
    {F f : ℝ → ℝ} (dF : ∀ u, HasDerivAt F (f u) u)
    (cost : ∀ u ∈ uIcc s t, ∀ v, h.step g s x u ⬝ᵥ v = 0 → rad v = 1 →
      0 ≤ (t-s)*(f u + shape g h u (h.step g s x u) v)) :
    ‖h.jac g s x t‖ ≤ 8 * Real.exp (F t - F s) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  let v := fun u => h.jac g s x u w
  have dv (u) : HasDerivAt v
      (-(fderiv ℝ (wind g h) (u, h.step g s x u) (0,v u))) u := by
    have d := (jac_deriv hv (wind g h)
      (fun t _ hx => wind_eq t hx) hc s hx u).clm_apply (hasDerivAt_const u w)
    rw [map_zero, add_zero] at d
    exact d
  rw [mul_comm 8, mul_assoc]
  refine (norm_le_rad _).trans ((energy dv dF (fun u hu =>
    pay (jac_tan hv hx s u w) (cost u hu))).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (rad2 (by decide) _).trans ?_
  dsimp only [v]
  rw [hv.raw.jac_self, show (8:ℝ) = 2*4 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ (proj_bound hx) w)
    (by norm_num)

/-! ## Cash in -/

lemma Pass.coupon {n} {d T χ L}
    (r : Pass n d T χ L g h) : Coupon (χ * T) (-height d) g h 0 (-T) := by
  have ht := (neg_neg_of_pos r.long).le
  refine ⟨fun x hx hs => ?_, r.rich, fun x hx => ⟨r.price hx, ?_⟩⟩
  · -- South: negative exponent!
    have k (u) : HasDerivAt (fun t => -(50 * d^(100*n))*t) (-(50 * d^(100*n))) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (-(50 * d^(100*n)))
    refine (jac_signed r.valid hx r.cd k (fun u hu v hv hm => ?_)).trans_lt ?_
    · rw [uIcc_of_le ht] at hu
      have h := (r.check u _ _ (h.rad_step ..) hv hm.le).2.2 (r.stays hx hs hu.1) hm
      rw [neg_add_eq_sub]
      exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)
    · rw [mul_zero, zero_sub, neg_mul_neg, r.period,
        mul_inv_cancel_right₀ (pow_pos r.pos _).ne',
        Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
        (Real.quadratic_le_exp_of_nonneg (by norm_num)) (by norm_num))
      norm_num
  · -- General: integrated fare fits within the distortion budget.
    obtain ⟨f, df, high⟩ := r.primitive x
    refine (jac_signed r.valid hx r.cd (fun u => (df u).neg)
      (fun u _ v hv hm => ?_)).trans_lt ?_
    · rw [neg_add_eq_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
        (sub_nonpos.mpr ((le_max_left ..).trans
          (r.check u _ _ (h.rad_step ..) hv hm.le).1))
    · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← lt_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
      exact lt_of_lt_of_le (by rarith [high, r.rich]) (Real.add_one_le_exp _)

public theorem make : API := by
  refine ⟨fun r => r.pass.mono ?_⟩
  rintro _ ⟨_, h⟩
  exact ⟨h.coupon, h.rise⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Coupon.make
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Coupon
