module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape
import Mathlib.Analysis.Complex.Schwarz

/-! Theta motion, the holomorphic operator and its estimates. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
open BSD.Common

namespace Move
open Filter
open scoped Topology
open Real (exp)
set_option autoImplicit false
set_option maxHeartbeats 40000

variable {M : Dyad} {S J n : ℕ}

/-- Analytic order lower bound in size language. Locally at the point suffices
(the other values are harmless by global boundedness); the constant isn't controlled. -/
def Damp (s : V ℂ n) (y : T ℂ) (J : ℕ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ w, sz s w ≤ A * rad (w-y) ^ J

/-- Displacement (before cells round the target). -/
def d (M : Dyad) (x : ℂ) := expC (x / M.m)

theorem m_d (M : Dyad) (x : ℂ) : M.m • d M x = expC x := by
  rw [d, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀]; exact_mod_cast M.m_pos.ne'

theorem scale_pos : 0 < scale := zero_lt_one.trans_le one_le_scale

def edge := (4 * scale)⁻¹

def gap := edge / (2 * scale)

theorem edge_pos : 0 < edge := by
  have := scale_pos
  unfold edge
  positivity

theorem gap_pos : 0 < gap :=
  div_pos edge_pos (by linarith [scale_pos])

/-- Fix entire gauges and a single constant big enough for both the
Gaussian and theta estimates. -/
structure Climate where
  c : ℝ
  entire : Entire c
  shear : Shear c
  C : ℝ
  ab : |c| ≤ C
  near (y : T ℂ) : g y ≤ exp C * (rad y)^2
  low (y : T ℂ) : gap ≤ rad y → exp (-C) ≤ g y

theorem climate (h : Polar) : Nonempty Climate := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨c, hc, hs⟩ := tuned.sound
  have := gap_pos
  let C := max |c| (max b (b / gap^2))
  have eC : C ≤ exp C := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp C)
  refine ⟨c, hc, hs, C, le_max_left .., fun y => (h y).2.1.trans ?_, fun y hy => ?_⟩
  · gcongr
    exact (le_max_of_le_right (le_max_left ..)).trans eC
  · calc
      _ = (exp C)⁻¹ := Real.exp_neg _
      _ ≤ (b / gap^2)⁻¹ :=
        inv_anti₀ (by positivity)
          ((le_max_of_le_right (le_max_right ..)).trans eC)
      _ = gap^2 / b := inv_div ..
      _ ≤ g y := (div_le_iff₀' hb).mpr
        ((pow_le_pow_left₀ gap_pos.le hy _).trans (h y).1)

namespace Climate

variable (K : Climate)

theorem C0 : 0 ≤ K.C := (abs_nonneg _).trans K.ab

theorem high (y : T ℂ) : g y ≤ exp K.C :=
  (K.near y).trans <| mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ (rad_nonneg _) ((rad_bound _).trans (by norm_num)))

/-- Entire gauge with displacement scaled by spacing. -/
theorem gauge (s : Work M ℂ S) (y : T ℂ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ‖f 0‖ = sz s y ∧
      ∀ x, ‖x‖ ≤ 1 →
        ‖f x‖ ≤ exp (K.C * S) * sz s (y + d M x) ∧
        sz s (y + d M x) ≤ exp (K.C * S) * ‖f x‖ := by
  obtain ⟨f, hf, h⟩ := K.entire s y
  refine ⟨fun x => f (x / M.m), fun _ => ((hf _).comp analyticAt_id.div_const).differentiableAt,
    by simpa using (h 0).symm, fun x hx => ?_⟩
  have hm : (M.m : ℝ) ≠ 0 := by exact_mod_cast M.m_pos.ne'
  rw [d, h]
  push_cast
  rw [norm_div, Complex.norm_natCast, show
      K.c * ((M.m : ℝ)^2 * S) * (‖x‖/M.m)^2 = K.c * S * ‖x‖^2 by field_simp]
  have e : |K.c * S * ‖x‖^2| ≤ K.C * S := by
    simp only [abs_mul, Nat.abs_cast, abs_pow, abs_norm]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans
      (mul_le_mul_of_nonneg_right K.ab (by positivity))
  constructor
  · rw [mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (by linarith [(abs_le.mp e).2]))
  · rw [mul_comm]
    gcongr
    linarith [(abs_le.mp e).1]

private theorem escape (x : ℂ) (hx : ‖x‖ = edge) (y : T ℂ) (hy : rad y ≤ gap) :
    gap ≤ rad (y + expC x) := by
  have := scale_pos
  have hx' : 2 * gap ≤ rad (expC x) := by
    rw [gap, show (2:ℝ) * (edge / (2*scale)) = ‖x‖/scale by rw [hx]; field_simp,
      div_le_iff₀' scale_pos]
    apply le_rad_expC
    rw [hx, edge]
    field_simp
    norm_num
  have h := rad_sub_le (y + expC x) y
  rw [add_sub_cancel_left] at h
  linarith

open Metric in
/-- Recover supremum away from the moving theta zeros. -/
theorem recover (s : Work M ℂ S) (y₀ : T ℂ) {A : ℝ}
    (h : ∀ y, gap ≤ rad (y₀ + M.m • y) → sz s y ≤ A) :
    loud s ≤ exp (K.C * S) * A := by
  refine loud_le.mpr fun y => ?_
  rcases le_total gap (rad (y₀ + M.m • y)) with hy|hy
  · exact (le_mul_of_one_le_left (sz_nonneg s y)
      (Real.one_le_exp (mul_nonneg K.C0 (by positivity)))).trans
      (mul_le_mul_of_nonneg_left (h y hy) (Real.exp_pos _).le)
  obtain ⟨f, hf, e, v⟩ := K.gauge s y
  rw [← e]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf.diffContOnCl
    (fun x hx => ?_) (subset_closure (mem_ball_self edge_pos))
  have he := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx)
  have hx1 : ‖x‖ ≤ 1 := he.le.trans <|
    inv_le_one_of_one_le₀ (by linarith [one_le_scale])
  refine (v x hx1).1.trans (mul_le_mul_of_nonneg_left (h _ ?_) (Real.exp_pos _).le)
  rw [smul_add, m_d, ← add_assoc]
  exact escape x he _ hy

open Metric in
private theorem schwarz (f : ℂ → ℂ) (hf : Differentiable ℂ f) {B D : ℝ}
    (hf1 : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ B)
    (hf2 : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ D * ‖x‖ ^ J)
    (x : ℂ) (hx : ‖x‖ < 1) :
    ‖f x‖ ≤ B * ‖x‖ ^ J := by
  cases J with
  | zero => simpa using hf1 x hx.le
  | succ J =>
    have h0 : f 0 = 0 := by simpa using hf2 0 (by simp)
    have hm : Set.MapsTo f (ball 0 1) (closedBall (f 0) B) := by
      intro z hz
      simpa [h0] using hf1 z (mem_ball_zero_iff.mp hz).le
    have hh : (fun z => f z - f 0) =o[𝓝 (0:ℂ)] (fun z => ‖z - 0‖ ^ J) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have e : ∀ᶠ z : ℂ in 𝓝 0, D * ‖z‖ < c :=
        (continuous_const.mul continuous_norm).continuousAt.eventually
          (gt_mem_nhds (by simpa using hc))
      filter_upwards [e, closedBall_mem_nhds (0:ℂ) zero_lt_one] with z hz hz1
      rw [h0, sub_zero, sub_zero, norm_pow, norm_norm]
      refine (hf2 z (mem_closedBall_zero_iff.mp hz1)).trans ?_
      rw [pow_succ', ← mul_assoc]
      gcongr
    simpa [h0] using Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
      hf.differentiableOn hm hh (mem_ball_zero_iff.mpr hx)

theorem rad_d (M : Dyad) (x : ℂ) :
    M.m * rad (d M x) ≤ scale * ‖x‖ := by
  have hm : (0:ℝ) < M.m := by exact_mod_cast M.m_pos
  rw [← le_div_iff₀' hm]
  refine (rad_expC_le _).trans ?_
  rw [norm_div, Complex.norm_natCast, mul_div_assoc]

private theorem exists_d (M : Dyad) (y : T ℂ) :
    ∃ x, d M x = y ∧ ‖x‖ ≤ scale * (M.m * rad y) := by
  have hm : (M.m:ℂ) ≠ 0 := by exact_mod_cast M.m_pos.ne'
  obtain ⟨v, rfl, hv⟩ := exists_min y
  refine ⟨M.m * period v, ?_, ?_⟩
  · rw [d, mul_div_cancel_left₀ _ hm, roll_apply]
  · rw [norm_mul, Complex.norm_natCast, mul_left_comm scale, ← hv]
    gcongr
    exact norm_period_le v

/-- Divide out the high zero and apply maximum modulus on a fixed disk
(in spacing units). -/
theorem decay (s : Work M ℂ S) (y : T ℂ) (h : Damp s y J) (w : T ℂ) :
    sz s w ≤ exp (2 * K.C * S) * loud s * (scale * (M.m * rad (w-y))) ^ J := by
  have hS := loud_nonneg s
  by_cases hh : 1 ≤ scale * (M.m * rad (w-y))
  · refine (sz_le_loud s w).trans ((le_mul_of_one_le_left hS (Real.one_le_exp ?_)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh)))
    have := K.C0
    positivity
  obtain ⟨x, hx, hx1⟩ := exists_d M (w-y)
  have hx' := hx1.trans_lt (not_le.mp hh)
  obtain ⟨f, hf, -, v⟩ := K.gauge s y
  have hf1 (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ exp (K.C * S) * loud s :=
    (v z hz).1.trans (mul_le_mul_of_nonneg_left (sz_le_loud ..) (Real.exp_pos _).le)
  obtain ⟨A, hA, h⟩ := h
  have hf2 (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖f z‖ ≤ exp (K.C * S) * (A * scale^J) * ‖z‖^J := by
    refine (v z hz).1.trans ?_
    rw [mul_assoc, mul_assoc A, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (h _).trans ?_
    rw [add_sub_cancel_left]
    have := rad_nonneg (d M z)
    gcongr
    exact (le_mul_of_one_le_left this (by exact_mod_cast M.m_pos)).trans (rad_d M z)
  have hv := (v x hx'.le).2
  rw [hx, add_sub_cancel] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left (schwarz f hf hf1 hf2 x hx')
    (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← two_mul, ← mul_assoc]
  gcongr

open LineBundle

include K in
/-- Algebraic zeros imply analytic zeros. Here the order request is even
and the base point permits isometric translation; shortcut by factoring
out the appropriate power of theta. -/
theorem damp_of_order (ℓ : ℕ) (hℓ : ℓ ≤ n) (y : T ℂ) (hy : (2*n) • y = 0)
    (s : V ℂ n) (h : ((2 * ℓ : ℕ):ℕ∞) ≤ s.order y) :
    Damp s y (2 * ℓ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  obtain ⟨e, he⟩ := (tuned.tight ℂ).shift hy
  let t := gpow' (θ ℂ) ℓ (one_mul ℓ)
  let b := Iso.powAdd (L ℂ) ℓ n
  have hh (w : T ℂ) :
      t.order w ≤ (b.symm.sections (shift e s)).order w := by
    rw [Iso.order_sections, order_shift, order_gpow']
    by_cases hw : w = 0
    · rw [hw, order_theta_zero, zero_add, mul_comm]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    · rw [order_theta hw, mul_zero]
      exact zero_le
  obtain ⟨u, hu⟩ := t.divides _ hh
  have e₁ : shift e s = t.gmul u := by
    apply b.symm.sections.injective
    rw [hu]
    exact (LinearEquiv.symm_apply_apply b.sections _).symm
  have := loud_nonneg u
  refine ⟨loud u * exp K.C ^ ℓ, by positivity, fun w => ?_⟩
  have hs := he s (w-y)
  rw [sub_add_cancel] at hs
  rw [← hs, e₁, sz_gmul, sz_gpow', mul_comm, mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul (sz_le_loud ..)
    (pow_le_pow_left₀ (g_nonneg _) (K.near _) _) (pow_nonneg (g_nonneg _) _) this

end Climate

/-- The cube shear, translated by the displacement, with a small theta
factor. Here `a` is input exponent and `S` output exponent, before multiplying
by the square of the spacing. Only `t` of that output exponent is the
auxiliary factor. The norm identity is written in output coordinates
`y + d M x` around a transported point. -/
structure Car (K : Climate) (M : Dyad) (S a t p : ℕ) where
  sum : a + t = S
  mat : ℂ → Work M ℂ a →ₗ[ℂ] Work M ℂ S
  hol (s : Work M ℂ a) (l : Work M ℂ S →ₗ[ℂ] ℂ) (x : ℂ) :
    AnalyticAt ℂ (fun z => l (mat z s)) x
  fare (x s y) :
    sz (mat x s) (y + d M x) =
      sz s y * g ((p+1) • expC x + M.m • y) ^ t * exp (K.c * (p * S * ‖x‖^2))

namespace Car

variable {a t p : ℕ}

/-- Apply centered cube motion with auxiliary factor a power of the zoomed theta. -/
theorem exists_car (K : Climate) (M : Dyad)
    (hs : a + t = S) (ha : a = p * t) :
    Nonempty (Car K M S a t p) := by
  have m0 : (M.m:ℝ) ≠ 0 := by exact_mod_cast M.m_pos.ne'
  let u := (zoom M.m (θ ℂ)).gpow t
  have H := K.shear (M.m^2 * a) _ p (by rw [ha]; ring) u
  rw [← mul_add, hs] at H
  obtain ⟨F, hf, fee⟩ := H
  refine ⟨hs, fun x => F (x/M.m), fun s l x => (hf s l _).comp analyticAt_id.div_const,
    fun x s y => ?_⟩
  rw [fee, sz_gpow, (tuned.tight ℂ).zoom]
  change sz s (y + d M x - d M x) *
    g (M.m • (y + d M x + p • d M x)) ^ t * exp _ = _
  rw [add_sub_cancel_right, smul_add, smul_add, smul_comm M.m p, m_d, add_smul, one_smul,
      show M.m • y + expC x + p • expC x = p • expC x + expC x + M.m • y by abel]
  congr 2
  rw [show M.m^2*a + p^2*(M.m^2*t) = M.m^2*(p*S) by rw [← hs, ha]; ring]
  push_cast
  rw [norm_div, Complex.norm_natCast]
  field_simp

variable {K : Climate} (r : Car K M S a t p)

/-- Passage cost of the theta factor and Gaussian normalization, in logs. -/
def toll (_r : Car K M S a t p) (x : ℂ) := K.C * (t + p * S * ‖x‖^2)

theorem upper_point (x : ℂ) (s : Work M ℂ a) (y : T ℂ) :
    sz (r.mat x s) (y + d M x) ≤ exp (r.toll x) * sz s y := by
  rw [r.fare, mul_assoc, mul_comm _ (sz s y)]
  apply mul_le_mul_of_nonneg_left _ (sz_nonneg ..)
  rw [toll, mul_add, mul_comm K.C (t:ℝ), Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (g_nonneg _) (K.high _) _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_abs_self _).trans K.ab)
      (by positivity))) (Real.exp_pos _).le (by positivity)

theorem upper (x : ℂ) (s : Work M ℂ a) :
    loud (r.mat x s) ≤ exp (r.toll x) * loud s := by
  refine loud_le.mpr fun y => ?_
  rw [← sub_add_cancel y (d M x)]
  exact (r.upper_point ..).trans (mul_le_mul_of_nonneg_left (sz_le_loud ..) (Real.exp_pos _).le)

theorem carries (x : ℂ) (s : Work M ℂ a) (y : T ℂ) (h : Damp s y J) :
    Damp (r.mat x s) (y + d M x) J := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨exp (r.toll x) * A, by positivity, fun w => ?_⟩
  rw [← sub_add_cancel w (d M x), add_sub_add_right_eq_sub, mul_assoc]
  exact (r.upper_point ..).trans (mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le)

theorem lower (x : ℂ) (s : Work M ℂ a) :
    loud s ≤ exp (K.C * a + r.toll x) * loud (r.mat x s) := by
  rw [Real.exp_add, mul_assoc]
  refine K.recover s ((p+1) • expC x) fun y hy => ?_
  rw [← div_le_iff₀' (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  apply le_trans _ (sz_le_loud _ (y + d M x))
  rw [r.fare, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sz_nonneg ..)
  rw [toll, ← neg_mul, mul_add, mul_comm (-K.C) (t:ℝ), Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le (K.low _ hy) _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_le.mp K.ab).1
      (by positivity))) (Real.exp_pos _).le (pow_nonneg (g_nonneg _) _)

end Car

end Move
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
