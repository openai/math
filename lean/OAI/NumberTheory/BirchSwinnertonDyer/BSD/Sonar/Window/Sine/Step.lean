module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine.Probe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Ladder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Locker
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Sharp truncation — time side

Apply the sine kernel to the right-continuous representative.
Cost by jumps using their spacing. Valid at every cutoff, including
the jump locations.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine

open BSDSpec BSDSpec.Sonar Windows Cut
open Real MeasureTheory Filter Set
open scoped Topology

variable {ι : Type}

/-! ## Probe error — formula with jumps -/

private def diff (H x : ℝ) : ℝ :=
  (if x ≤ 0 then total H else 0) - ∫ t in x..1, kernel H t

private theorem cost :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H x : ℝ, 1 ≤ H → |x| ≤ 1 → ‖diff H x‖ ≤ C / (1+H*|x|) := by
  obtain ⟨C,hC,k⟩ := tail
  refine ⟨C,hC,fun H x hH hx => ?_⟩
  specialize k H |x| hH (abs_nonneg x) hx
  unfold diff
  split_ifs with h
  · rw [abs_of_nonpos h] at k ⊢
    rw [total, ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_kernel H).intervalIntegrable (-1:ℝ) x)
      ((continuous_kernel H).intervalIntegrable x 1), add_sub_cancel_right]
    simpa only [kernel_neg, neg_neg] using
      (show ‖∫ t in (-1:ℝ)..x, kernel H (-t)‖ ≤ _ by
        rw [intervalIntegral.integral_comp_neg, neg_neg]; exact k)
  · rw [abs_of_pos (not_le.mp h)] at k ⊢
    rwa [zero_sub, norm_neg]

private theorem stair {u : ι → ℝ} (g : Ladder u) (c : ι → ℝ) (y H : ℝ) :
    front u c y * total H - (∫ t in (-1:ℝ)..1, front u c (y+t) * kernel H t)
      = ∑ i ∈ g.top (y+1) with y + -1 < u i, c i * diff H (u i - y) := by
  let K := fun t => kernel H (t-y)
  have kc : Continuous K := (continuous_kernel H).comp (by fun_prop)
  let φ := fun x => ∫ t in y+1..x, K t
  have d (x) : HasDerivAt φ (K x) x :=
    intervalIntegral.integral_hasDerivAt_right (kc.intervalIntegrable ..)
      kc.stronglyMeasurable.stronglyMeasurableAtFilter kc.continuousAt
  have l (x) : φ x = -(∫ t in x-y..1, kernel H t) := by
    rw [← intervalIntegral.integral_symm]
    simp [φ, K, intervalIntegral.integral_comp_sub_right]
  have l₀ : φ (y + -1) = -total H := by rw [l, add_sub_cancel_left]; rfl
  have l₁ : φ (y+1) = 0 := by simp [φ]
  have hab : y + -1 ≤ y + 1 := by linarith
  have k := g.abel c hab (fun x _ => d x) kc.continuousOn
  rw [l₀, l₁, ← intervalIntegral.integral_comp_add_left] at k
  simp only [K, add_sub_cancel_left, mul_zero, mul_neg, zero_sub, neg_neg] at k
  rw [k, g.front_top c hab, g.front_top c (show y ≤ y+1 by linarith),
    g.front_top _ hab, g.front_self, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [diff, l, sub_nonpos]
  split_ifs <;> first | ring1 | exfalso; linarith

/-! ## Summing by spacing -/

variable {q : ι → ℕ} {t : ι → ℕ → ℂ}

private def bin (y u : ℝ) : ℕ :=
  ⌊exp (y+1) * |u-y|⌋₊

private theorem same_bin (h : Band q) {y : ℝ} {i j : ι × ℕ}
    (hi : |time q i - y| ≤ 1) (hj : |time q j - y| ≤ 1)
    (b : bin y (time q i) = bin y (time q j))
    (side : time q i ≤ y ↔ time q j ≤ y) :
    size q i = size q j := by
  have k : |exp (y+1) * (time q i - time q j)| < 1 := by
    have d : |exp (y+1)*|time q i-y| - exp (y+1)*(|time q j-y|)| < 1 := by
      let X := fun i => exp (y+1) * |time q i-y|
      have e (i) : (bin y (time q i) : ℝ) ≤ X i ∧ X i < bin y (time q i)+1 :=
        ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
      have a := e i
      rw [b] at a
      change |X i - X j| < 1
      exact abs_lt.mpr (by constructor <;> linarith [e j])
    by_cases s : time q i ≤ y
    · rw [abs_of_nonpos (sub_nonpos.mpr s), abs_of_nonpos (sub_nonpos.mpr (side.mp s))] at d
      rw [← abs_neg]
      convert d using 2
      ring
    · rw [abs_of_pos (sub_pos.mpr (not_le.mp s)),
          abs_of_pos (sub_pos.mpr (not_le.mp (side.not.mp s)))] at d
      convert d using 2
      ring
  rw [abs_mul, abs_of_pos (exp_pos _)] at k
  have d : |(size q i : ℝ) - size q j| < 1 := by
    rw [← h.exp_time, ← h.exp_time]
    refine lt_of_le_of_lt ?_ k
    refine (convex_Iic (y+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx => by rw [norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr hx)
      (by rw [mem_Iic]; linarith [(abs_le.mp hj).2]) (by rw [mem_Iic]; linarith [(abs_le.mp hi).2])
  obtain ⟨d1,d2⟩ := abs_lt.mp d
  have : size q i < size q j + 1 := by exact_mod_cast (show (size q i : ℝ) < size q j + 1 by linarith)
  have : size q j < size q i + 1 := by exact_mod_cast (show (size q j : ℝ) < size q i + 1 by linarith)
  omega

/-- Each bin has boundedly many jumps; harmonic summation. -/
private theorem bins (h : Band q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y H : ℝ, 1 ≤ y → 0 < H → ∀ s : Finset (ι × ℕ),
      (∀ i ∈ s, |time q i - y| ≤ 1) →
      ∑ i ∈ s, 1 / (1+H*|time q i-y|) ≤ C * (1 + exp (y+1)/H*(3*y)) := by
  obtain ⟨d, hd⟩ := h.thin
  refine ⟨2*d, by positivity, fun y H hy hH s hs => ?_⟩
  let N := ⌊exp (y+1)⌋₊
  let w (j : ℕ) := 1 / (1 + H * (j/exp (y+1)))
  have k : ∑ j ∈ Finset.range (N+1), w j ≤ 1 + exp (y+1)/H*(3*y) := by
    have a : ∑ j ∈ Finset.range N, ((j : ℝ)+1)⁻¹ ≤ 3*y := by
      have b := harmonic_floor_le_one_add_log (exp (y+1)) (one_le_exp_iff.mpr (by linarith))
      rw [harmonic, log_exp] at b
      push_cast at b
      exact b.trans (by linarith)
    rw [Finset.sum_range_succ', add_comm]
    refine add_le_add (by simp [w]) (le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    unfold w
    push_cast; field_simp; linarith [exp_pos (y+1)]
  have wp j : 0 ≤ w j := by unfold w; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity))
  rw [Finset.mul_sum]
  refine group_bound (g := fun i => bin y (time q i)) (fun i hi => ?_) (fun j _ t ht => ?_)
  · rw [Finset.mem_range,Nat.lt_succ_iff]
    exact Nat.floor_mono (mul_le_of_le_one_right (exp_pos _).le (hs i hi))
  · rw [mul_assoc]
    apply sum_split (fun i => time q i ≤ y)
    intro r hr g
    rcases r.eq_empty_or_nonempty with e | ⟨i,hi⟩
    · rw [e, Finset.sum_empty]; positivity
    have nr : r.card ≤ d := by
      refine hd (size q i) r (fun a ha => ?_)
      obtain ⟨is, ei⟩ := ht i (hr hi)
      obtain ⟨as', ea⟩ := ht a (hr ha)
      refine same_bin h (hs a as') (hs i is) (ea.trans ei.symm) ?_
      rcases g with g|g
      · exact iff_of_true (g a ha) (g i hi)
      · exact iff_of_false (g a ha) (g i hi)
    calc
      _ ≤ ∑ _i ∈ r, w j := by
        refine Finset.sum_le_sum fun a ha => ?_
        unfold w
        have k : (j : ℝ) ≤ exp (y+1) * |time q a-y| :=
          (ht a (hr ha)).2 ▸ Nat.floor_le (by positivity)
        apply one_div_le_one_div_of_le (by positivity)
        gcongr 1 + H*?_
        exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
      _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr

private theorem jump_size (h : Carrier q t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y → ∀ i, |time q i - y| ≤ 1 →
      ‖(atom q t i).re‖ ≤ C*y / exp (y/2) := by
  obtain ⟨C, k⟩ := h.weil
  refine ⟨2 * |C| * exp (1/2), by positivity, fun y hy i hi => ?_⟩
  have u := h.time_pos i
  obtain ⟨l,r⟩ := abs_le.mp hi
  have a : ‖amp q t i‖ ≤ |C| / exp (time q i / 2) := by
    rw [amp, norm_div, norm_div, norm_neg, Complex.norm_natCast,
      ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, norm_of_nonneg (by positivity)]
    specialize k i
    rw [← h.exp_time] at k ⊢
    rw [← exp_half] at k
    rw [show exp (time q i) = exp (time q i / 2) * exp (time q i / 2)
      by rw [← exp_add, add_halves], ← div_div]
    gcongr
    rw [div_le_iff₀ (exp_pos _)]
    refine ((div_le_self (norm_nonneg _) (by simp)).trans k).trans ?_
    gcongr; exact le_abs_self _
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [atom_eq, norm_mul, Complex.norm_real, norm_of_nonneg u.le]
  calc
    _ ≤ time q i * (|C| / exp (time q i / 2)) := mul_le_mul_of_nonneg_left a u.le
    _ ≤ 2*y * (|C| / exp (y/2 - 1/2)) := by gcongr <;> linarith
    _ = _ := by rw [exp_sub]; field_simp

private theorem bin_rate {y H : ℝ} (hy : 1 ≤ y) (hH : bandwidth y ≤ H) :
    y/exp (y/2) * (1+exp (y+1)/H*(3*y)) ≤ (8+exp 1*3)/y := by
  have hp := (exp_pos _).trans_le (bandwidth_ge hy)
  have p : 0 < y := by positivity
  rw [mul_add,add_div]
  refine add_le_add ?_ ?_
  · rw [mul_one, div_le_div_iff₀ (by positivity) p]
    have := pow_div_factorial_le_exp (y/2) (by positivity) 2
    norm_num [Nat.factorial] at this
    linarith
  · calc
      _ ≤ y/exp (y/2) * (exp (y+1)/bandwidth y*(3*y)) := by gcongr
      _ = _ := by
        rw [bandwidth, exp_add, show exp y = exp (y/2)*exp (y/2) by rw [← exp_add, add_halves]]
        field_simp

private theorem jumps (h : Carrier q t) :
    let f := front (time q) (fun i => (atom q t i).re)
    ∃ C : ℝ, ∀ y H : ℝ, 1 ≤ y → bandwidth y ≤ H →
      ‖f y * total H - (∫ t in (-1:ℝ)..1, f (y+t) * kernel H t)‖ ≤ C / y := by
  intro f
  let c := fun i => (atom q t i).re
  have g : Ladder (time q) := ⟨h.time_pos, h.finite_time⟩
  obtain ⟨C,hC,sum⟩ := bins h.toBand
  obtain ⟨D,hD,jump⟩ := jump_size h
  obtain ⟨B,hB,d⟩ := cost
  refine ⟨D*B*C*(8+exp 1*3), ?_⟩
  intro y H hy hH
  have p : 0 < y := by positivity
  have h1 : 1 ≤ H :=
    (one_le_exp_iff.mpr (by positivity)).trans ((bandwidth_ge hy).trans hH)
  let s := (g.top (y+1)).filter (fun i => y + -1 < time q i)
  have hs (i) (hi : i ∈ s) : |time q i - y| ≤ 1 := by
    obtain ⟨l,r⟩ := Finset.mem_filter.mp hi
    exact abs_le.mpr (by constructor <;> linarith [g.mem_top.mp l])
  unfold f
  rw [stair g c]
  refine (norm_sum_le ..).trans ?_
  have t := mul_le_mul_of_nonneg_left (sum y H hy (by positivity) s hs)
    (by positivity : 0 ≤ D*y/exp (y/2)*B)
  refine le_trans ?_ (t.trans ?_)
  swap
  · rw [show D*y/exp (y/2)*B*(C*_) =
        (D*B*C) * (y/exp (y/2)*(1+exp (y+1)/H*(3*y))) by ring,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (bin_rate hy hH) (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_mul]
  refine (mul_le_mul (jump y hy i (hs i hi)) (d H _ h1 (hs i hi)) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [div_eq_mul_one_div B,mul_assoc]

private lemma base {y : ℝ} (hy : 1 ≤ y) : exp (-y) ≤ 1 - exp (-y) := by
  rw [exp_neg]; have := add_one_le_exp y
  field_simp; linarith

private lemma ray {y : ℝ} (hy : 1 ≤ y) :
    ‖log (1-exp (-y))‖ ≤ 1/y := by
  have p := (exp_pos _).trans_le (base hy)
  rw [Real.norm_eq_abs,abs_of_nonpos (log_nonpos p.le (by linarith [exp_pos (-y)]))]
  refine (neg_le_neg (one_sub_inv_le_log_of_pos p)).trans ?_
  rw [show -(1 - (1-exp (-y))⁻¹) = exp (-y)/(1-exp (-y)) by field_simp;ring,
    div_le_div_iff₀ p (by positivity)]
  rw [exp_neg]
  field_simp
  linarith [add_one_le_exp y]

/-- Time side of the sharp-cutoff formula. -/
public theorem temporal (h : Carrier q t) (r b d : ℝ) :
    let F := fun y => front (time q) (fun i => (atom q t i).re) y - r*y + b
    let Y := fun y => F y - d * log (1-exp (-y))
    ∃ C : ℝ, ∀ᶠ y in atTop, ∀ H, bandwidth y ≤ H → ‖F y - probe Y y H‖ ≤ C / y := by
  intro F Y
  obtain ⟨B,hB,k⟩ := ramp
  obtain ⟨C,j⟩ := jumps h
  let M := ‖r‖ + ‖d‖
  obtain ⟨u,hu⟩ := eventually_atTop.mp total_eventual
  refine ⟨‖d‖ + (C + B*M*48), ?_⟩
  filter_upwards [eventually_ge_atTop 2, bandwidth_tendsto.eventually (eventually_ge_atTop u)]
    with y hy yu H hH
  have py : 1 ≤ y := by linarith
  have pH : 1 ≤ H :=
    (one_le_exp_iff.mpr (by positivity)).trans ((bandwidth_ge py).trans hH)
  have ht := hu H (yu.trans hH)
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y y) _).trans (add_le_add ?_ ?_)
  · unfold Y
    rw [sub_sub_cancel,norm_mul,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (ray py) (norm_nonneg _)
  let f := front (time q) (fun i => (atom q t i).re)
  let g x := b-r*(y+x)-d*log (1-exp (-(y+x)))
  let v x := exp (-(y+x))
  let g' x := -r - d * (v x / (1-v x))
  have vb (x) (hx : x ∈ Icc (-1:ℝ) 1) : v x ≤ 1 - v x := base (by linarith [hx.1])
  have pos x hx := (exp_pos _).trans_le (vb x hx)
  have der (x) (hx : x ∈ Icc (-1) 1) : HasDerivAt g (g' x) x ∧ ‖g' x‖ ≤ M := by
    constructor
    · have a := (hasDerivAt_id' x).const_add y
      simpa [g,g',v] using! ((a.const_mul r).const_sub b).sub
        (((a.neg.exp.const_sub 1).log (pos x hx).ne').const_mul d)
    · refine (norm_sub_le ..).trans (add_le_add (norm_neg _).le ?_)
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg (exp_pos _).le (pos x hx).le)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (pos x hx)).mpr (vb x hx))
  have vc : ContinuousOn v (Icc (-1) 1) := by unfold v; fun_prop
  specialize k H M pH (by unfold M; positivity) g g' der
    (continuousOn_const.sub (continuousOn_const.mul
      (vc.div (continuousOn_const.sub vc) (fun x hx => (pos x hx).ne'))))
  have hp : log (1+H) / H ≤ 48 / y := by
    refine le_trans ?_ (price_band hy hH)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have l : log (1+H) ≤ log 2 + log H := by
      rw [← log_mul (by norm_num) (by positivity)]
      exact log_le_log (by positivity) (by linarith)
    nlinarith [log_nonneg pH,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  replace k := k.trans (mul_le_mul_of_nonneg_left hp (by unfold M; positivity))
  have kc := (continuous_kernel H).continuousOn (s := uIcc (-1) 1)
  have gi : IntervalIntegrable g volume (-1) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (fun x hx =>
      (der x hx).1.continuousAt.continuousWithinAt)
  have l : Ladder (time q) := ⟨h.time_pos, h.finite_time⟩
  have fi : IntervalIntegrable (fun x => f (y+x)) volume (-1) 1 := by
    simpa only [add_sub_cancel_left] using
      (l.int_front (fun i => (atom q t i).re) (show y + -1 ≤ y + 1 by linarith)).comp_add_left y
  rw [probe, ← mul_div_cancel_right₀ (Y y) (show total H ≠ 0 from by positivity), ← sub_div,
    norm_div, norm_of_nonneg (show 0 ≤ total H by positivity)]
  refine (div_le_self (norm_nonneg _) ht).trans ?_
  rw [intervalIntegral.integral_congr
      (g := fun x => f (y+x)*kernel H x + g x*kernel H x)
      (by intro _ _; unfold Y F f g; ring),
    intervalIntegral.integral_add (fi.mul_continuousOn kc) (gi.mul_continuousOn kc),
    show Y y = f y + g 0 from by unfold Y F f g; rw [add_zero]; ring,
    add_mul, add_sub_add_comm,add_div,mul_div_assoc (B*M)]
  exact (norm_add_le ..).trans (add_le_add (j y H py hH) k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine
