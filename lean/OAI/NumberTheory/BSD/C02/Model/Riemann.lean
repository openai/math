module
public import OAI.NumberTheory.BSD.C02.Model.Active
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Riemann sums on frequency cells

Use two measures on frequencies: log-frequency measure, with total
on active cells tending to the log bandwidth; and the analogous
measure weighted by frequency itself. We need these convergence results
even though activation uses **left endpoint** membership in the band.
Both cases are handled by telescoping increments of a continuous
function after snapping the thresholds (endpoints of the band) to
boundaries of cells.

The log-frequency results are recast to account for rounding of
durations; this way we can transfer the discrete rectangle formulas
directly.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Real Filter Topology

namespace Cell

open scoped Classical

variable (p : Nat.Primes)

private lemma one_lt : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt

private lemma pos : 0 < (p.val : ℝ) := one_pos.trans (one_lt p)

private lemma snap {d : ℝ} (hd : 0 < d) (t : ℝ) (n : ℕ+) :
    ∃ s, t ≤ s ∧ s ≤ t + d * width p n ∧
      (∀ c : Cell n, d * c.left p < t → d * c.right p ≤ s) ∧
      (∀ c : Cell n, t ≤ d * c.left p → s ≤ d * c.left p) := by
  -- Only need to move t if it is in an open cell.
  by_cases h : ∃ c : Cell n, d * c.left p < t ∧ t < d * c.right p
  · obtain ⟨c, hL, hR⟩ := h
    refine ⟨d * c.right p, hR.le, ?_, ?_, ?_⟩
    · rw [← right_sub_left p c, mul_sub]; cash
    · intro i hi
      rcases lt_trichotomy i c with h|rfl|h
      · exact mul_le_mul_of_nonneg_left
          ((right_le_left p h).trans (c.left_lt_right p).le) hd.le
      · exact le_rfl
      · exact False.elim <| hi.not_ge <| hR.le.trans
          (mul_le_mul_of_nonneg_left (right_le_left p h) hd.le)
    · intro i hi
      rcases lt_trichotomy i c with h|rfl|h
      · exact False.elim <| hL.not_ge <| hi.trans
          (mul_le_mul_of_nonneg_left ((i.left_lt_right p).le.trans (right_le_left p h)) hd.le)
      · exact (hL.not_ge hi).elim
      · exact mul_le_mul_of_nonneg_left (right_le_left p h) hd.le
  · exact ⟨t, le_rfl, le_add_of_nonneg_right (mul_nonneg hd.le (width_pos p n).le),
      fun i hi => le_of_not_gt fun g => h ⟨i, hi, g⟩, fun _ hi => hi⟩

variable {f : ℝ → ℝ}

private def part (f : ℝ → ℝ) (t : ℝ) (j : ℤ) {n : ℕ+} (c : Cell n) : ℝ :=
  if (p.val : ℝ)^j * c.left p < t then
    f ((p.val : ℝ)^j * c.right p) - f ((p.val : ℝ)^j * c.left p)
  else 0

private def edge (f : ℝ → ℝ) (t : ℝ) (j : ℤ) : ℝ :=
  f (min ((p.val : ℝ)^j) t)

private lemma tendsto_part (hf : ∀ x, 0 < x → ContinuousAt f x) {t : ℝ} (ht : 0 < t) (j : ℤ) :
    Tendsto (fun n => ∑ c : Cell n, part p f t j c) divF
      (𝓝 (edge p f t (j+1) - edge p f t j)) := by
  have hd := zpow_pos (pos p) j
  choose s h₁ h₂ hL hR using snap p hd t
  have hs : Tendsto s divF (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h₁ h₂
    simpa only [mul_zero, add_zero] using
      ((tendsto_width p).const_mul ((p.val : ℝ)^j)).const_add t
  have edge_lim (i) : Tendsto (fun n => edge p f (s n) i) divF (𝓝 (edge p f t i)) :=
    (hf _ (lt_min (zpow_pos (pos p) i) ht)).tendsto.comp (tendsto_const_nhds.min hs)
  refine ((edge_lim (j+1)).sub (edge_lim j)).congr fun n => ?_
  dsimp [edge]
  have eqn := sum_diff p n (fun x => f (min ((p.val : ℝ)^j * x) (s n)))
  rw [mul_one] at eqn
  rw [zpow_add_one₀ (pos p).ne', ← eqn]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc := mul_le_mul_of_nonneg_left (c.left_lt_right p).le hd.le
  rw [part]
  split
  · rename_i h
    rw [min_eq_left (hL n c h), min_eq_left (hc.trans (hL n c h))]
  · rename_i h
    have g := hR n c (le_of_not_gt h)
    rw [min_eq_right g, min_eq_right (g.trans hc), sub_self]

private lemma telescope (g : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (g (j+1) - g j) = g b - g a := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ n h ih =>
    rw [Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_insert_right h,
        Finset.sum_insert (by simp), ih, sub_add_sub_cancel]

private lemma tendsto_parts (hf : ∀ x, 0 < x → ContinuousAt f x)
    {a b : ℤ} {t : ℝ} (ha : (p.val : ℝ)^a ≤ t) (hb : t ≤ (p.val : ℝ)^b) :
    Tendsto (fun n => ∑ j ∈ Finset.Ico a b, ∑ c : Cell n, part p f t j c) divF
      (𝓝 (f t - f ((p.val : ℝ)^a))) := by
  have ht := (zpow_pos (pos p) a).trans_le ha
  have hab := (zpow_right_strictMono₀ (one_lt p)).le_iff_le.mp (ha.trans hb)
  have h := tendsto_finsetSum (Finset.Ico a b) fun j _ => tendsto_part p hf ht j
  rwa [telescope _ hab, edge, edge, min_eq_left ha, min_eq_right hb] at h

variable (I : Band)

private lemma part_sub {n : ℕ+} (f : ℝ → ℝ) (j : ℤ) (c : Cell n) :
    part p f I.lower⁻¹ j c - part p f I.upper⁻¹ j c =
      if Active p I j (c.left p) then
        f ((p.val : ℝ)^j * c.right p) - f ((p.val : ℝ)^j * c.left p)
      else 0 := by
  have h := inv_strictAnti₀ I.lower_pos I.lower_lt_upper
  simp only [part, Active, Set.mem_Ico]
  by_cases h₁ : (p.val : ℝ)^j * c.left p < I.upper⁻¹
  · simp [h₁, h₁.not_ge, h₁.trans h]
  · simp [h₁, le_of_not_gt h₁]

private lemma active_mem {n : ℕ+} (c : Cell n)
    {a b : ℤ} (ha : (p.val : ℝ)^a ≤ I.upper⁻¹) (hb : I.lower⁻¹ ≤ (p.val : ℝ)^b)
    {j : ℤ} (hj : Active p I j (c.left p)) : j ∈ Finset.Ico a b := by
  have z := zpow_right_strictMono₀ (one_lt p)
  have pos := zpow_pos (pos p) j
  rw [Finset.mem_Ico, ← Int.lt_add_one_iff, ← z.lt_iff_lt, ← z.lt_iff_lt (a := j)]
  constructor
  · refine (ha.trans hj.1).trans_lt ?_
    rw [zpow_add_one₀ (Cell.pos p).ne']
    exact mul_lt_mul_of_pos_left (c.left_mem p).2 pos
  · exact (le_mul_of_one_le_right pos.le (c.one_le_left p)).trans_lt (hj.2.trans_le hb)

private lemma tendsto_diff (hf : ∀ x, 0 < x → ContinuousAt f x) :
    Tendsto (fun n => ∑ c : Cell n,
      if h : ∃ j, Active p I j (c.left p) then
        f ((p.val : ℝ)^h.choose * c.right p) - f ((p.val : ℝ)^h.choose * c.left p)
      else 0)
      divF (𝓝 (f I.lower⁻¹ - f I.upper⁻¹)) := by
  have h := (inv_strictAnti₀ I.lower_pos I.lower_lt_upper).le
  obtain ⟨a, ha, _⟩ := exists_mem_Ico_zpow (inv_pos.mpr I.upper_pos) (one_lt p)
  obtain ⟨b, _, hb⟩ := exists_mem_Ico_zpow (inv_pos.mpr I.lower_pos) (one_lt p)
  have g := (tendsto_parts p hf (ha.trans h) hb.le).sub (tendsto_parts p hf ha (h.trans hb.le))
  rw [sub_sub_sub_cancel_right] at g
  refine g.congr fun n => ?_
  simp only [← Finset.sum_sub_distrib, part_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ∃ j, Active p I j (c.left p)
  · rw [dite_eq_left hc, Finset.sum_eq_single_of_mem hc.choose
        (active_mem p I c ha hb.le hc.choose_spec), ite_eq_left hc.choose_spec]
    exact fun j _ hj => ite_eq_right fun e => hj (e.unique hc.choose_spec)
  · rw [dite_eq_right hc]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => hc ⟨j, e⟩

/-- Scale multiplier p^(-j) on a band, zero if inactive there. -/
@[expose] public def scale {n : ℕ+} (c : Cell n) : ℝ :=
  if h : ∃ j, Active p I j (c.left p) then (p.val : ℝ)^(-h.choose) else 0

public lemma scale_active {n : ℕ+} {c : Cell n} {j : ℤ}
    (h : Active p I j (c.left p)) : c.scale p I = (p.val : ℝ)^(-j) := by
  have g : ∃ j, Active p I j (c.left p) := ⟨j, h⟩
  rw [scale, dite_eq_left g, g.choose_spec.unique h]

public lemma tendsto_scale :
    Tendsto (fun n => ∑ c : Cell n, c.wt p * c.scale p I) divF
      (𝓝 (I.upper - I.lower)) := by
  have h := tendsto_diff p I (f := fun x => -x⁻¹)
    fun _ hx => (continuousAt_id.inv₀ hx.ne').neg
  rw [inv_inv, inv_inv, neg_sub_neg] at h
  refine h.congr fun n => Finset.sum_congr rfl fun c _ => ?_
  rw [scale]
  split
  · rw [zpow_neg, neg_sub_neg, mul_inv_rev, mul_inv_rev, wt, sub_mul]
  · rw [mul_zero]

private def logWt {n : ℕ+} (c : Cell n) : ℝ :=
  Real.log (c.right p) - Real.log (c.left p)

private lemma tendsto_logWt :
    Tendsto (fun n => ∑ c : Cell n, c.logWt p) divF (𝓝 (Real.log p.val)) := by
  simp only [logWt, sum_diff p _ Real.log, Real.log_one, sub_zero]
  exact tendsto_const_nhds

private lemma tendsto_active_logWt :
    Tendsto (fun n => ∑ c : Cell n,
      if ∃ j, Active p I j (c.left p) then c.logWt p else 0) divF (𝓝 I.ell) := by
  have h := tendsto_diff p I fun _ hx => Real.continuousAt_log hx.ne'
  rw [Real.log_inv, Real.log_inv, I.log_upper, I.log_lower, neg_sub_neg] at h
  refine h.congr fun n => Finset.sum_congr rfl fun c _ => ?_
  split
  · rename_i e
    have l := c.left_pos p
    have r := l.trans (c.left_lt_right p)
    have z := (zpow_pos (pos p) e.choose).ne'
    rw [log_mul z l.ne', log_mul z r.ne', add_sub_add_left_eq_sub, logWt]
  · rfl

private lemma logWt_bounds {n : ℕ+} (c : Cell n) :
    c.wt p * c.left p ≤ c.logWt p ∧ c.logWt p ≤ c.wt p * c.right p := by
  have h {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      Real.log y - Real.log x ≤ (x⁻¹ - y⁻¹) * y := by
    rw [← Real.log_div hy.ne' hx.ne', sub_mul, inv_mul_cancel₀ hy.ne', ← div_eq_inv_mul]
    exact Real.log_le_sub_one_of_pos (div_pos hy hx)
  have l := c.left_pos p
  have r := l.trans (c.left_lt_right p)
  refine ⟨?_, h l r⟩
  simpa only [neg_sub, ← neg_mul, wt, logWt] using neg_le_neg (h r l)

end Cell

namespace Tower

variable {K : NF} {v : K.Pl} (T : Tower v) {D : ℝ}

/-- Normalized duration step length per cell. -/
@[expose] public def dval (D : ℝ) (n : ℕ+) (c : Cell n) : ℝ :=
  T.d D n c * (T.P n).μ / n

private lemma approx_dval (hD : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in divF, ∀ c, |T.dval D n c - c.left v.1 * D| ≤ ε := by
  filter_upwards [T.d_approx D hD ε hε] with n hn c
  rw [dval]
  cash only [hn c, show 0 < (n : ℝ) by positivity]

private lemma approx_logWt (hD : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in divF, ∀ c : Cell n,
      |c.wt v.1 * T.dval D n c - D * c.logWt v.1| ≤ c.wt v.1 * ε := by
  have h : Tendsto (fun n => Cell.width v.1 n * D) divF (𝓝 0) := by
    simpa only [zero_mul] using (Cell.tendsto_width v.1).mul_const D
  filter_upwards [T.approx_dval hD (half_pos hε),
    h.eventually (gt_mem_nhds (half_pos hε))] with n hn hwidth c
  change Cell.width v.1 n * D < ε / 2 at hwidth
  rw [← c.right_sub_left v.1] at hwidth
  cash only [hn c, c.logWt_bounds v.1, hwidth, c.wt_pos v.1, hD, hε]

open scoped Classical

private lemma tendsto_dval_ite (hD : 0 ≤ D) (g : (n : ℕ+) → Cell n → Prop)
    {L : ℝ}
    (h : Tendsto (fun n => ∑ c : Cell n, if g n c then c.logWt v.1 else 0) divF (𝓝 L)) :
    Tendsto (fun n => ∑ c : Cell n, c.wt v.1 * (if g n c then T.dval D n c else 0))
      divF (𝓝 (D * L)) := by
  refine (h.const_mul D).congr_dist (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  filter_upwards [T.approx_logWt hD hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans_lt ?_
  calc
    _ ≤ ∑ c : Cell n, c.wt v.1 * ε := by
      refine Finset.sum_le_sum fun c _ => ?_
      split
      · exact hn c
      · simpa only [mul_zero, sub_self, abs_zero] using mul_nonneg (c.wt_pos v.1).le hε.le
    _ < ε := by
      rw [← Finset.sum_mul, Cell.sum_wt]
      exact mul_lt_of_lt_one_left hε (sub_lt_self _ (inv_pos.mpr (Cell.pos v.1)))

/-- Log-frequency measure for the whole register. -/
public lemma tendsto_dval (hD : 0 ≤ D) :
    Tendsto (fun n => ∑ c : Cell n, c.wt v.1 * T.dval D n c) divF
      (𝓝 (D * Real.log v.1.val)) := by
  simpa only [↓reduceIte] using T.tendsto_dval_ite hD (fun _ _ => True)
    (L := Real.log v.1.val) (by simpa only [↓reduceIte] using Cell.tendsto_logWt v.1)

/-- Log-frequency measure on a band. -/
public lemma tendsto_active_dval (I : Band) (hD : 0 ≤ D) :
    Tendsto (fun n => ∑ c : Cell n, c.wt v.1 *
      (if ∃ j, Active v.1 I j (c.left v.1) then T.dval D n c else 0)) divF
      (𝓝 (D * I.ell)) :=
  T.tendsto_dval_ite hD (fun _ c => ∃ j, Active v.1 I j (c.left v.1))
    (Cell.tendsto_active_logWt v.1 I)

end Tower
end OAI.NumberTheory.BSD.C02
