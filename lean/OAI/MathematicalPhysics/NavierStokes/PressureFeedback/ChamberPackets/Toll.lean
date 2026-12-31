module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Toll.Read
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RegularityCalculusForRawFields
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.ElemBasic
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ChamberPackets.Toll

open Set
open Real (sqrt)
open scoped FastNormed

def loc (m : ℝ) := √(m - 1)

def width (δ m : ℝ) := 1.002 * δ * m / loc m

def box (x a w : ℝ) := min w (max 0 (a + w / 2 - x))

def pairBox (x a w : ℝ) := box x a w + box x (-a) w

/-- Raw `ShearAmplifier.bump`, extended by zero on low modes. -/
def ramp (δ x m : ℝ) :=
  if 2 ≤ m then 0.600 / √δ * pairBox x (loc m) (width δ m) else 0

section Ramp

variable {δ m n k x y : ℝ}

lemma box_cost {a b w v d : ℝ} (hd : 0 ≤ d)
    (hw : w ≤ d + v) (hx : a + w / 2 - x ≤ d + (b + v / 2 - y)) :
    box x a w - box y b v ≤ d := by
  unfold box
  rw [sub_le_iff_le_add, ← min_add_add_left, ← max_add_add_left]
  exact min_le_min hw (max_le_max (by simpa) hx)

-- The two centers move in opposite directions. Hence the cost at
-- fixed width is that of a *single* ramp.
lemma box_move {w a b : ℝ} (hw : 0 ≤ w) :
    box x a w - box x b w ≤ min w (max 0 (a - b)) := by
  apply le_min
  · exact (sub_le_self _ (by unfold box; positivity)).trans (min_le_left ..)
  · apply box_cost (le_max_left ..) (le_add_of_nonneg_left (le_max_left ..))
    linear_combination le_max_right 0 (a - b)

lemma box_width (a w v : ℝ) :
    box x a w - box x a v ≤ |w - v| := by
  have hd := abs_nonneg (w - v)
  have := le_abs_self (w - v)
  exact box_cost hd (by linarith) (by linarith)

lemma pair_move {a b w v : ℝ} (hv : 0 ≤ v) :
    pairBox x a w - pairBox x b v ≤ min v |a - b| + 2 * |w - v| := by
  have h : min v (max 0 (a - b)) + min v (max 0 (-a - -b)) ≤ min v |a - b| := by grind
  unfold pairBox
  linear_combination box_width (x := x) a w v + box_width (x := x) (-a) w v +
    box_move (x := x) (a := a) (b := b) hv +
    box_move (x := x) (a := -a) (b := -b) hv + h

lemma ramp_time {d : ℝ} (hd : 0 ≤ d) (hy : y - x ≤ d) (hδ : 0 < δ) :
    ramp δ x m - ramp δ y m ≤ 2 / √δ * d := by
  have h (b w) : box x b w - box y b w ≤ d :=
    box_cost hd (le_add_of_nonneg_left hd) (by linarith)
  have h' (a w) : pairBox x a w - pairBox y a w ≤ 2 * d := by
    rw [pairBox, pairBox, add_sub_add_comm, two_mul]
    exact add_le_add (h ..) (h ..)
  unfold ramp
  split
  · rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left (h' ..) (by positivity)).trans
    pay [hδ, hd, show (0.600 : ℝ) ≤ 1 by norm_num]
  · rw [sub_self]
    positivity

lemma ramp_anti (hd : 0 < δ) (h : x ≤ y) : ramp δ y m ≤ ramp δ x m := by
  simpa using ramp_time (m := m) le_rfl (sub_nonpos.mpr h) hd

lemma ramp_lips (hd : 0 < δ) :
    |ramp δ x m - ramp δ y m| ≤ 2 / √δ * |x - y| := by
  have h := abs_nonneg (x - y)
  exact abs_sub_le_iff.mpr ⟨ramp_time h (by rw [abs_sub_comm]; exact le_abs_self _) hd,
    ramp_time h (le_abs_self _) hd⟩

lemma ramp_nonneg (hd : 0 < δ) : 0 ≤ ramp δ x m := by
  unfold ramp
  split
  · have : 0 ≤ m := by linarith
    unfold pairBox box width loc
    positivity
  · exact le_rfl

/-- The uniform little-o estimate, with a fixed numerical margin. -/
lemma ramp_upper (hd : δ ∈ Ioc (0 : ℝ) 1e-30) :
    ramp δ x m ≤ 1e-8 * √m := by
  unfold ramp
  split
  · rename_i hm
    have h (a w) : pairBox x a w ≤ 2 * w := by
      rw [pairBox, two_mul]
      exact add_le_add (min_le_left ..) (min_le_left ..)
    apply (mul_le_mul_of_nonneg_left (h ..) (by positivity)).trans
    unfold width loc
    pay [hm, hd.1, hd.2, show m / 2 ≤ m - 1 by linarith]
  · positivity

-- Square-root differences.
lemma conjugate (hm : 0 ≤ m) (hk : 0 ≤ k) :
    |√k - √m| * (√k + √m) = |k - m| := by
  rw [← abs_of_nonneg (show 0 ≤ √k + √m by positivity)]
  rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hm, Real.sq_sqrt hk]

lemma width_alt (hm : 2 ≤ m) :
    width δ m = 1.002 * δ * (loc m + (loc m)⁻¹) := by
  have h : 0 < m - 1 := by linarith
  unfold width loc
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

lemma width_diff (hd : 0 < δ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    |width δ k - width δ m| ≤
      1.002 * δ * (|loc k - loc m| + |loc k - loc m|) := by
  have ha : 1 ≤ loc k := Real.one_le_sqrt.mpr (by linarith)
  have hb : 1 ≤ loc m := Real.one_le_sqrt.mpr (by linarith)
  rw [width_alt hk, width_alt hm, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  gcongr
  rw [add_sub_add_comm]
  refine (abs_add_le ..).trans (add_le_add (le_refl _) ?_)
  rw [inv_sub_inv' (by linarith) (by linarith), abs_mul, abs_mul, abs_sub_comm]
  pay [ha, hb]

lemma ramp_close (hd : δ ∈ Ioc (0 : ℝ) 1e-30)
    (hn : 1 ≤ n) (hdist : |k - m| ≤ n) (close : 1e6 * n ≤ m) :
    ramp δ x k - ramp δ x m ≤ 0.43 * √n := by
  have hm : 2 ≤ m := by linarith
  have hk : 2 ≤ k := by linarith [(abs_le.mp hdist).1]
  have hm₀ : 0 < m := by linarith only [hm]
  have major {i} (h : (0.999 : ℝ) ^ 2 * m ≤ i - 1) :
      0.999 * √m ≤ loc i := by unfold loc; pay [h, hm₀]
  have ha : 0.999 * √m ≤ loc m := major (by linarith only [hn, close])
  have hb : 0.999 * √m ≤ loc k := major (by linarith only [hn, close, (abs_le.mp hdist).1])
  have hs : 2 * 0.999 * √m ≤ loc k + loc m := by linear_combination hb + ha
  have h : |loc k - loc m| * (loc k + loc m) ≤ n := by
    unfold loc
    rw [conjugate (by linarith only [hm]) (by linarith only [hk]), sub_sub_sub_cancel_right]
    exact hdist

  -- Geometric mean of displacement and width.
  have hc : min (width δ m) |loc k - loc m| ≤ 0.712 * √δ * √n := by
    unfold width
    pay [ha, hm₀, hs, h, hd.1, show (1.002 : ℝ) ≤ 0.712 ^ 2 * (2 * 0.999 ^ 2) by norm_num]
  have hl : |loc k - loc m| ≤ √n := by pay [hs, h, close, hn]
  have hw : 0 ≤ width δ m := by unfold width loc; pay [hm, hd.1]
  rw [ramp, ramp, ite_eq_left hk, ite_eq_left hm, ← mul_sub]
  have hw' : 2 * |width δ k - width δ m| ≤ 0.003 * √δ * √n := by
    pay [hd.1, hd.2, hl, width_diff hd.1 hm hk]
  have h := (pair_move (x := x) hw).trans (add_le_add hc hw')
  rw [← add_mul, ← add_mul, show (0.712 : ℝ) + 0.003 = 0.715 by norm_num] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  pay [hd.1, show (0.600 : ℝ) * 0.715 ≤ 0.43 by norm_num]

lemma sqrt_gain (hn : 1 ≤ n) (hm : n ≤ m) (hdist : |k - m| ≤ n) :
    √k - √m ≤ n / (2 * √m) := by
  have hn₀ : 0 < n := by linarith
  have hm₀ := hn₀.trans_le hm
  have hk : k ≤ m + n := by linarith [(abs_le.mp hdist).2]
  have h := conjugate hm₀.le (add_nonneg hm₀.le hn₀.le)
  rw [add_sub_cancel_left, abs_of_pos hn₀] at h
  have ha : 2 * √m ≤ √(m + n) + √m := by
    rw [two_mul]
    gcongr
    linarith
  refine le_trans (sub_le_sub_right (Real.sqrt_le_sqrt hk) _) ?_
  apply (le_abs_self _).trans
  pay [ha, hm₀, h]

/-- Subadditivity margin. -/
lemma ramp_margin (hd : δ ∈ Ioc (0 : ℝ) 1e-30)
    (hn : 1 ≤ n) (hm : n ≤ m) (hdist : |k - m| ≤ n) {r} (hr : 0.45 ≤ r) :
    ramp δ x k - ramp δ x m ≤ r * (√m + √n - √k) := by
  have g := sqrt_gain hn hm hdist
  have hh : √n / 2 ≤ √m + √n - √k := by
    have : n / (2 * √m) ≤ √n / 2 := by pay [hn, hm]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr ((by positivity : 0 ≤ √n / 2).trans hh))
  rcases le_total (1e6 * n) m with close | far
  · apply (ramp_close hd hn hdist close).trans
    have : n / (2 * √m) ≤ 0.01 * √n := by pay [hn, close]
    linarith [Real.sqrt_nonneg n]
  · refine (sub_le_self _ (ramp_nonneg hd.1)).trans ((ramp_upper hd).trans ?_)
    have hk : k ≤ m + n := by linarith [(abs_le.mp hdist).2]
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk) (by norm_num)).trans
    pay [hh, hn, hm, far]

end Ramp

/-! ## Tariff -/

def ρ (i : Fin 6) : ℝ := 0.455 - 0.001 * i.val

lemma range_ρ (i : Fin 6) : 0.45 ≤ ρ i ∧ ρ i ≤ 0.455 := by
  have h : (i.val : ℝ) ≤ 5 := by exact_mod_cast show i.val ≤ 5 by omega
  unfold ρ
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

lemma ρ_gap {i j : Fin 6} (h : i < j) : ρ j + 0.001 ≤ ρ i := by
  have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
  unfold ρ; linarith

abbrev mass (p : CostBounds) (m : ℕ) : ℝ :=
  √(m : ℝ) + p.S ^ (-0.075 : ℝ) * m

/-- Parameters for raw toll construction (in particular endpoints
for clamping, and focus location as a function of longitude). -/
structure Grid (p : CostBounds) where
  δ : ℝ
  a : ℝ
  b : ℝ
  f : ℝ → ℝ

namespace Grid

variable {p : CostBounds} (g : Grid p)

structure Ok : Prop where
  small : g.δ ∈ Ioc (0 : ℝ) 1e-30
  big : p.S⁻¹ ≤ g.δ
  lips (y z) : |g.f y - g.f z| ≤ p.a 812 * |y - z|

def x (t z : ℝ) : ℝ := p.S * (clip g.a g.b t - g.f z)

/-- The tariff exponent: tier × (square root + linear) + double ramp. -/
def β (i : Fin 6) (t z : ℝ) (m : ℕ) :=
  ρ i * mass p m + ramp g.δ (g.x t z) m

def w (i : Fin 6) : Weight :=
  fun t z m => p.G ^ g.β i t z m

variable {g} {i j : Fin 6} {t s y z : ℝ} {m n k : ℕ}

lemma β_zero : g.β i t z 0 = 0 := by simp [β, mass, ramp]

variable [p.Ready]

lemma g_bound (p : CostBounds) [p.Ready] : 1 ≤ p.G := by spend []

lemma log_bound (p : CostBounds) [p.Ready] : 1 ≤ Real.log p.G ∧ Real.log p.G ≤ p.L := by
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log p.G_pos]
    exact Real.exp_one_lt_three.le.trans (by spend [])
  · rw [← CostBounds.Ready.log_V]
    exact Real.log_le_log p.G_pos (by spend [])

lemma ratio (g : Grid p) (i : Fin 6) (t z s y : ℝ) (m : ℕ) :
    g.w i t z m / g.w i s y m = Real.exp (Real.log p.G *
      (ramp g.δ (g.x t z) m - ramp g.δ (g.x s y) m)) := by
  rw [w, w, ← Real.rpow_sub p.G_pos, β, β, add_sub_add_left_eq_sub,
    Real.rpow_def_of_pos p.G_pos]

lemma sqrt_mass (p : CostBounds) [p.Ready] (m : ℕ) : √(m : ℝ) ≤ mass p m := by
  have := p.S_pos
  exact le_add_of_nonneg_right (by positivity)

namespace Ok

variable (h : g.Ok)
include h

lemma subadd (h₁ : n ≤ m) (h₂ : k ≤ m + n) (h₃ : m ≤ k + n) :
    g.β i t z k ≤ g.β i t z m + g.β i t z n := by
  by_cases hn : n = 0
  · rw [show k = m by omega, hn, β_zero, add_zero]
  have h₁' : (n : ℝ) ≤ m := by exact_mod_cast h₁
  have h₂' : (k : ℝ) ≤ m + n := by exact_mod_cast h₂
  have h₃' : (m : ℝ) ≤ k + n := by exact_mod_cast h₃
  have hd : |(k : ℝ) - m| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hr : 0 ≤ ρ i := le_trans (by norm_num) (range_ρ i).1
  have := p.S_pos
  unfold β mass
  linear_combination
    ramp_margin (x := g.x t z) h.small hc h₁' hd (range_ρ i).1 +
    ρ i * p.S ^ (-0.075 : ℝ) * h₂' +
    ramp_nonneg (x := g.x t z) (m := n) h.small.1

lemma lower : 0.45 * mass p m ≤ g.β i t z m := by
  have h0 := (Real.sqrt_nonneg _).trans (sqrt_mass p m)
  unfold β
  exact (mul_le_mul_of_nonneg_right (range_ρ i).1 h0).trans
    (le_add_of_nonneg_right (ramp_nonneg h.small.1))

lemma nonneg : 0 ≤ g.β i t z m :=
  (mul_nonneg (by norm_num) ((Real.sqrt_nonneg _).trans (sqrt_mass p m))).trans h.lower

lemma upper : g.β i t z m ≤ 0.4551 * mass p m := by
  have h0 := (Real.sqrt_nonneg _).trans (sqrt_mass p m)
  have ha := ramp_upper (x := g.x t z) (m := m) h.small
  unfold β
  linarith [sqrt_mass p m, mul_le_mul_of_nonneg_right (range_ρ i).2 h0]

lemma gap (hl : i < j) : g.β j t z m ≤ g.β i t z m * 0.9999 := by
  have hu := h.upper (i := i) (t := t) (z := z) (m := m)
  have h0 := (Real.sqrt_nonneg _).trans (sqrt_mass p m)
  unfold β at *
  linarith [mul_le_mul_of_nonneg_right (ρ_gap hl) h0]

lemma law (i) : Subrate (g.w i) where
  one_le _ _ _ := Real.one_le_rpow (g_bound p) h.nonneg
  zero _ _ := by rw [w, β_zero, Real.rpow_zero]
  add t z m n := by
    unfold w
    rw [← Real.rpow_add p.G_pos]
    apply Real.rpow_le_rpow_of_exponent_le (g_bound p)
    rcases le_total n m with hle | hle
    · exact h.subadd hle le_rfl (by omega)
    · rw [add_comm (g.β ..)]
      exact h.subadd hle (by omega) (by omega)
  sub t z m n := by
    unfold w
    rw [← Real.rpow_add p.G_pos]
    apply Real.rpow_le_rpow_of_exponent_le (g_bound p)
    rcases le_total n m with hle | hle
    · exact h.subadd hle (by omega) (by omega)
    · rw [Nat.sub_eq_zero_of_le hle, β_zero]
      exact add_nonneg h.nonneg h.nonneg
  time ht _ _ := by
    apply Real.rpow_le_rpow_of_exponent_le (g_bound p)
    unfold β
    gcongr
    apply ramp_anti h.small.1
    unfold x clip
    have := p.S_pos
    gcongr

lemma high (hm : p.M < m) : p.x 1.14 ≤ g.w i t z m := by
  rw [CostBounds.Ready.x_eq, w, Real.rpow_def_of_pos p.G_pos, Real.exp_le_exp]
  have hl := h.lower (i := i) (t := t) (z := z) (m := m)
  have hm' : (p.M : ℝ) < m := by exact_mod_cast hm
  push_cast
  spend [hm', hl, log_bound p]

lemma ceiling (hm : m ≤ 1000 * p.M) : g.w i t z m ≤ p.x 1.16 := by
  rw [CostBounds.Ready.x_eq, w, Real.rpow_def_of_pos p.G_pos, Real.exp_le_exp]
  have hl := h.upper (i := i) (t := t) (z := z) (m := m)
  have hm' : (m : ℝ) ≤ 1000 * p.M := by exact_mod_cast hm
  push_cast
  spend [hm', Nat.cast_nonneg (α := ℝ) m, hl, log_bound p]

lemma local_ratio {e : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1)
    (hd : |g.x t z - g.x s y| ≤ e / p.S) :
    |g.w i t z m / g.w i s y m - 1| ≤ e := by
  have hl : |Real.log p.G * (ramp g.δ (g.x t z) m - ramp g.δ (g.x s y) m)| ≤ e / 2 := by
    rw [abs_mul, abs_of_pos ((by norm_num : (0 : ℝ) < 1).trans_le (log_bound p).1)]
    spend [he₀, log_bound p, ramp_lips (x := g.x t z) (y := g.x s y) (m := m) h.small.1, hd, h.big]
  rw [ratio]
  exact (Real.abs_exp_sub_one_le (hl.trans (by linarith))).trans (by linarith)

lemma near (hz : |z - y| ≤ (p.a 814)⁻¹) : g.w i t z m ≤ 2 * g.w i t y m := by
  have hx : |g.x t z - g.x t y| ≤ 1 / p.S := by
    unfold x
    rw [← mul_sub, abs_mul, sub_sub_sub_cancel_left, abs_sub_comm, abs_of_pos p.S_pos]
    spend [h.lips z y, hz]
  have hh := (abs_le.mp (h.local_ratio (i := i) (m := m) zero_le_one le_rfl hx)).2
  rw [← div_le_iff₀ (show 0 < g.w i t y m from Real.rpow_pos_of_pos p.G_pos _)]
  linarith

lemma slow (ht : |t - s| ≤ (p.V ^ 9)⁻¹) :
    |g.w i t z m / g.w i s z m - 1| ≤ (p.V ^ 2)⁻¹ := by
  apply h.local_ratio (by spend []) (by spend [])
  have hc : |clip g.a g.b t - clip g.a g.b s| ≤ |t - s| :=
    (abs_max_sub_max_le_max ..).trans (max_le (by simp)
      ((abs_min_sub_min_le_max ..).trans (max_le le_rfl (by simp))))
  unfold x
  rw [← mul_sub, abs_mul, sub_sub_sub_cancel_right, abs_of_pos p.S_pos]
  spend [hc, ht]

lemma floor : p.G ^ (0.45 * √(m : ℝ)) ≤ g.w i t z m :=
  Real.rpow_le_rpow_of_exponent_le (g_bound p)
    ((mul_le_mul_of_nonneg_left (sqrt_mass p m) (by norm_num)).trans h.lower)

omit h in
lemma continuous : Continuous (fun t => g.w i t z m) := by
  unfold w
  simp only [Real.rpow_def_of_pos p.G_pos]
  unfold β ramp
  split
  · unfold pairBox box x clip
    fun_prop
  · exact continuous_const

lemma charges (c : Camera p) (hw : c.w = g.w)
    (hf : ∀ X ∈ c.A 1000, ∀ z, |z - X 2| ≤ (p.a 811.99)⁻¹ → g.f z = g.f (X 2)) :
    Toll c g.a g.b where
  tariff _ _ _ _ := by
    rw [hw]
    exact Real.rpow_le_rpow_of_exponent_le (g_bound p) h.upper
  law i := by rw [hw]; exact h.law i
  weaken hij t z m := by
    rw [hw]
    rcases hij.eq_or_lt with rfl | hl
    · exact le_rfl
    · refine Real.rpow_le_rpow_of_exponent_le (g_bound p) ((h.gap hl).trans ?_)
      exact mul_le_of_le_one_right h.nonneg (by norm_num)
  discount hij t z m := by
    rw [hw, w, w, ← Real.rpow_mul p.G_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (g_bound p) (h.gap hij)
  high _ _ _ _ hm := by rw [hw]; exact h.high hm
  upper _ _ _ _ hm := by rw [hw]; exact h.ceiling hm
  near hz _ _ _ _ := by rw [hw]; exact h.near hz
  active hx _ hz _ _ _ := by
    rw [hw]
    unfold w β x
    rw [hf _ hx _ hz]
  continuous _ _ _ := by rw [hw]; exact continuous
  slow _ _ _ _ _ ht := by rw [hw]; exact h.slow ht
  lower _ _ _ _ := by rw [hw]; exact h.floor
  clamp i t := by
    rw [hw]
    funext z m
    unfold w β x
    rw [show clip g.a g.b (clip g.a g.b t) = clip g.a g.b t by
      unfold clip
      exact le_antisymm (max_le (le_max_left ..) (min_le_left ..))
        (max_le (le_max_left ..) (le_max_of_le_right
          (le_min (le_max_right ..) (min_le_right ..))))]

end Ok

end Grid
end PressureFeedback.ChamberPackets.Toll

/-! ## Focus lifting -/

namespace PressureFeedback.ChamberPackets.Toll

open Analysis.AsymptoticField Set Filter _root_.MeasureTheory
open scoped Topology FastNormed FastVector

section

variable [p : Params] [Scale]

section Focus

variable {f : 𝓡 → 𝓡} {A : RepresentativeSequence (Set R3)} [Separated p]

/- Use a continuous representative of the derivative. Mute it on the
open union of slightly enlarged active stripes: this doesn't affect
its reading, since the active zone has a larger flat buffer. Then
integrate back. -/
def mute (A : RepresentativeSequence (Set R3)) (i : ℕ) : Set ℝ :=
  {y | ∃ x ∈ A i, |y - x 2| < ((bills i).a 811.95)⁻¹}

lemma Focus.zero (h : Focus f A) {Y : RepresentativeSequence ℝ} {y}
    (hY : Represents Y y) (hy : Ev i, Y i ∈ mute A i) : dirDerivWithin univ 1 f y = 0 := by
  obtain ⟨X, hx⟩ := holds_exists.mp hy
  obtain ⟨z, hz, hf⟩ := h.flat X (hx.mono fun _ a => a.1)
  have ha : |y - z| ≤ cpowN (-p.B 811.95) := by
    apply (hY.sub hz).abs.le (represents_cpowN _)
    rw [scalePower_neg]
    exact hx.mono fun _ a => a.2.le
  have hb : ‖y - z‖ < Real.exp (-p.B 811.9) := by
    have h' := norm_le_of_abs_le ha
    rw [norm_cpowN] at h'
    exact h'.trans_lt (by trop [])
  have he : f =ᶠ[𝓝 y] fun _ => f z := by
    filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds hb)] with u hu
    exact hf u (le_of_lt hu)
  rw [dirDerivWithin, fderivWithin_univ, he.fderiv_eq, fderiv_const_apply]
  rfl

lemma Focus.derivative (h : Focus f A) :
    ∃ d, RepOn d (dirDerivWithin univ 1 f) univ ∧
      (∀ i a b, IntervalIntegrable (d i) volume a b) ∧
      (∀ i y, ‖d i y‖ ≤ (bills i).a 812) ∧ (∀ i y, y ∈ mute A i → d i y = 0) := by
  obtain ⟨g, hg, hc⟩ := (h.reg.cd uniqueDiffOn_univ 1).ni.exists_rep_continuous
  let L (i) := (bills i).a 812
  let c (i) (y : ℝ) := clip (-L i) (L i) (g i y)
  have hc' (i) : Continuous (c i) :=
    continuous_const.max ((hc i).min continuous_const)
  refine ⟨fun i => (mute A i)ᶜ.indicator (c i), ?_, ?_, ?_,
    fun i y hy => indicator_of_notMem (show y ∉ (mute A i)ᶜ from fun e => e hy) _⟩
  · intro Y y hy hY
    by_cases h' : Ev i, Y i ∈ mute A i
    · rw [h.zero hY h']
      exact Represents.zero.congr (h'.mono fun i hi =>
        (indicator_of_notMem (show Y i ∉ (mute A i)ᶜ from fun e => e hi) _).symm)
    have hi := hg hy hY
    have hb : ‖dirDerivWithin univ 1 f y‖ < Real.exp (p.B 812) := (h.bound y).trans_lt (by trop [])
    apply hi.congr
    filter_upwards [holds_not.mpr h', hi.eventually_lt hb] with i hi' hb'
    obtain ⟨hi₁, hi₂⟩ := abs_lt.mp (show |g i (Y i)| < L i from hb')
    rw [indicator_of_mem (mem_compl hi')]
    exact (clip_eq ⟨hi₁.le, hi₂.le⟩).symm
  · intro i a b
    have ho : IsOpen (mute A i) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro y ⟨x, hx, hxy⟩
      filter_upwards [(continuous_id.sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds hxy)] with z hz
      exact ⟨x, hx, hz⟩
    exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      ((hc' i).intervalIntegrable a b)).indicator ho.measurableSet.compl)
  · intro i y
    have : 0 < L i := scalePower_pos _ _
    change _ ≤ L i
    rw [Real.norm_eq_abs]
    dsimp only [indicator]
    split
    · exact abs_le.mpr (clip_mem (by linarith) _)
    · simpa using this.le

lemma Focus.lift (h : Focus f A) :
    ∃ g, RepOn g f univ ∧ (∀ i y z, |g i y - g i z| ≤ (bills i).a 812 * |y - z|) ∧
      (∀ i, (bills i).Ready → ∀ X ∈ A i, ∀ y, |y - X 2| ≤ ((bills i).a 811.99)⁻¹ →
        g i y = g i (X 2)) := by
  obtain ⟨d, hd, hint, hb, hzero⟩ := h.derivative
  obtain ⟨c, hc⟩ := exists_represents (f 0)
  let g (i) (y : ℝ) := (∫ v in (0 : ℝ)..y, d i v) + c i
  have sub (i y z) : g i y - g i z = ∫ v in z..y, d i v := by
    unfold g
    rw [add_sub_add_right_eq_sub,
      intervalIntegral.integral_interval_sub_left (hint ..) (hint ..)]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro Y y _ hY
    have e : intervalIntegral 0 y (dirDerivWithin univ 1 f) = f y - f 0 :=
      intervalIntegral_eq_sub_of_derivWithin ordConnected_univ h.reg.ni
        (fun x hx => (h.reg.diff x hx).hasFDerivWithinAt.hasDerivWithinAt) (mem_univ _) (mem_univ _)
    have hd' : RepOn d (dirDerivWithin univ 1 f) (uIcc 0 y) := fun _ _ _ => hd (mem_univ _)
    have ht := hd'.intervalIntegral_of_integrable Represents.zero hY (.of_forall fun _ => hint ..)
    rw [e] at ht
    simpa using ht.add hc
  · intro i y z
    rw [sub]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => hb i v)
  · intro i hi X hx y hy
    rw [← sub_eq_zero, sub]
    have he (v) (hv : v ∈ uIcc (X 2) y) : d i v = 0 := by
      have hv' := abs_sub_left_of_mem_uIcc hv
      exact hzero _ _ ⟨X, hx, (hv'.trans hy).trans_lt (by spend [])⟩
    rw [intervalIntegral.integral_congr he]
    simp

end Focus

/-! ## Reading the discount -/

def delta := scalePower (-(p.B 700 / 100))

lemma delta_bounds :
    Ev i, delta i ∈ Ioc (0 : ℝ) 1e-30 ∧ (bills i).S⁻¹ ≤ delta i := by
  let d := p.B 700 / 100
  have h := Params.B_pos p 700
  have hd : 0 < d := div_pos h (by norm_num)
  have he : d ≤ p.B 700 := div_le_self h.le (by norm_num)
  have hs : Tendsto delta ultra (𝓝 0) := by
    rw [delta, scalePower_neg]
    exact (scalePower_tendsto hd).inv_tendsto_atTop
  filter_upwards [hs.eventually (ge_mem_nhds (show (0 : ℝ) < 1e-30 by norm_num))]
    with i hi
  refine ⟨⟨scalePower_pos _ _, hi⟩, ?_⟩
  simpa only [delta, scalePower_neg] using! scalePower_mono (neg_le_neg he) i

lemma read_ramp {M X : RepresentativeSequence ℝ} {m u t}
    (hm : Represents M m) (hM : Ev i, 2 ≤ M i)
    (hx : Represents X (ShearAmplifier.u u t)) :
    Represents (fun i => ramp (delta i) (X i) (M i)) (ShearAmplifier.bump m u t) := by
  have hd : Represents delta ShearAmplifier.Δ := represents_cpowN _
  have hl := (hm.sub Represents.one).csqrt
  have h₂ : Represents (fun _ => (2 : ℝ)) (2 : 𝓡) := Represents.ofNat _
  have hp := csqrt_pos.mpr (show 0 < m - 1 by linarith [h₂.le hm hM])
  have hr : Represents (fun _ => (1.002 : ℝ)) (1.002 : 𝓡) := Represents.ofScientific ..
  have hs : Represents (fun _ => (0.600 : ℝ)) (0.600 : 𝓡) := Represents.ofScientific ..
  have hw := ((hr.mul hd).mul hm).div hl hp.ne'
  have hramp {A a} (ha : Represents A a) := hw.min <|
    Represents.zero.max ((ha.add (hw.div h₂ (by norm_num))).sub hx)
  have hp : 0 < ShearAmplifier.Δ := cpowN_pos _
  apply ((hs.div hd.csqrt (csqrt_pos.mpr hp).ne').mul
    ((hramp hl).add (hramp hl.neg))).congr
  filter_upwards [hM] with i hi
  rw [ramp, ite_eq_left hi]
  rfl

end

/-- For each geometry with a focus clock, obtain tolls valid through
the active zone and reading the KH discount everywhere in height. -/
public theorem issue :
    ∀ᶠ p in separated, ∀ [Scale] {focus : 𝓡 → 𝓡} {A : RepresentativeSequence (Set R3)},
      @Focus p _ focus A → ∀ a b : RepresentativeSequence ℝ, ∃ w,
        (Ev i, ∀ c : Camera (@bills p _ i), c.A 1000 ⊆ A i → c.w = w i →
          Toll c (a i) (b i)) ∧
        @Reads p _ focus w a b := by
  filter_upwards [eventually_isSeparated, provided_ready] with p sep hp
  intro sc f A hf a b
  have hb : Ev i, (bills i).Ready := hp
  obtain ⟨F, hF, hlips, hflat⟩ := hf.lift
  let g i : Grid (bills i) := ⟨delta i, a i, b i, F i⟩
  refine ⟨fun i => (g i).w, ?_, ?_⟩
  · filter_upwards [hb, delta_bounds] with i hi hδ c hA hw
    have hok : (g i).Ok := ⟨hδ.1, hδ.2, hlips i⟩
    exact hok.charges c hw fun X hX => hflat i hi X (hA hX)
  -- Ratio: tier term cancels, leaving the exponential of a nonpositive
  -- quantity. This allows descent even if the weights are enormous.
  intro S T Z M s t z m hS hT hZ hM hr J
  have hm : Ev i, (2 : ℝ) ≤ M i := hr.mono fun _ hi => by exact_mod_cast hi.2.2.2
  have hS' : Represents (fun i => clip (a i) (b i) (S i)) s :=
    hS.congr (hr.mono fun _ hi => (clip_eq ⟨hi.1, hi.2.1.trans hi.2.2.1⟩).symm)
  have hT' : Represents (fun i => clip (a i) (b i) (T i)) t :=
    hT.congr (hr.mono fun _ hi => (clip_eq ⟨hi.1.trans hi.2.1, hi.2.2.1⟩).symm)
  have hF' := hF (mem_univ z) hZ
  have hscale : Represents (fun i => (bills i).S) ShearAmplifier.S := represents_cpowN _
  have hbumpS := read_ramp hM hm (hscale.mul (hS'.sub hF'))
  have hbumpT := read_ramp hM hm (hscale.mul (hT'.sub hF'))
  have hlog : Represents (fun i => Real.log (bills i).G) ShearAmplifier.Λ :=
    (represents_cpowN _).clog (cpowN_pos _).ne'
  have harg := hlog.mul (hbumpT.sub hbumpS)
  have hnonpos : ShearAmplifier.Λ *
    (ShearAmplifier.bump m (f z) t - ShearAmplifier.bump m (f z) s) ≤ 0 := by
    apply harg.le Represents.zero
    filter_upwards [hb, hr] with i hi hri
    refine mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg (by spend []))
      (sub_nonpos.mpr (ramp_anti (scalePower_pos _ _) ?_))
    have := (bills i).S_pos
    have := hri.2.1
    unfold clip
    gcongr
  apply (harg.cexp (.of_nonpos hnonpos)).congr
  filter_upwards [hb] with i hi
  exact ((g i).ratio ..).symm

end PressureFeedback.ChamberPackets.Toll

end

end OAI.MathematicalPhysics.NavierStokes
