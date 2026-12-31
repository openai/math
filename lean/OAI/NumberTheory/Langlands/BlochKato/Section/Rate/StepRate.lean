module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# One-dimensional slope at infinity and finite differences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology

/-- Slope at positive infinity. -/
def Rate (f : ℝ → ℝ) (s : ℝ) : Prop :=
  Tendsto (fun a => f a / a) atTop (𝓝 s)

namespace Rate

variable {f : ℝ → ℝ} {s d : ℝ}

theorem tendsto (h : Rate f s) : Tendsto (fun a => f a / a) atTop (𝓝 s) := h

theorem neg (h : Rate f s) : Rate (fun a => -f a) (-s) := by
  simp only [Rate, neg_div]; exact h.tendsto.neg

/-- Secants along an arithmetic progression. -/
theorem progression (h : Rate f s) (hd : 0 ≤ d) (a : ℝ) :
    Tendsto (fun n : ℕ => (f (a + n*d) - f a) / n) atTop (𝓝 (d*s)) := by
  obtain rfl | pos := hd.eq_or_lt
  · simp
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have x := tendsto_atTop_add_const_left _ a (cast.atTop_mul_const pos)
  have l := (((tendsto_const_nhds (x := a)).div_atTop cast).add_const d).mul
    (h.tendsto.comp x)
  have l' := l.sub ((tendsto_const_nhds (x := f a)).div_atTop cast)
  rw [zero_add, sub_zero] at l'
  refine l'.congr' ?_
  filter_upwards [cast.eventually (eventually_gt_atTop 0), x.eventually (eventually_gt_atTop 0)]
    with n hn hpos
  rw [Function.comp_apply, sub_div]
  have eq : a / n + d = (a + n*d) / n := by rw [add_div, mul_div_cancel_left₀ _ hn.ne']
  rw [eq, div_mul_eq_mul_div, mul_div_cancel₀ _ hpos.ne']

theorem step (h : Rate f s) (hd : 0 ≤ d) (a c : ℝ)
    (hstep : ∀ n : ℕ, c ≤ f (a + n*d + d) - f (a + n*d)) :
    c ≤ d*s := by
  have h' (n : ℕ) : c * n ≤ f (a + n*d) - f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_mul, one_mul, ← add_assoc]
      exact (add_le_add ih (hstep n)).trans_eq (by ring)
  refine ge_of_tendsto (h.progression hd a) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (le_div_iff₀ (by exact_mod_cast hn)).mpr (h' n)

theorem backward (h : Rate f s) (hd : 0 ≤ d) {c : ℝ}
    (hstep : ∀ᶠ a in atTop, c ≤ f a - f (a - d)) :
    c ≤ d*s := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hstep
  refine h.step hd a c fun n => ?_
  simpa using ha (a + n*d + d) (by
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hd)).trans
      (le_add_of_nonneg_right hd))

theorem diff_limit_le (h : Rate f s) (hd : 0 ≤ d) {c}
    (lim : Tendsto (fun a => f a - f (a-d)) atTop (𝓝 c)) :
    c ≤ d*s := by
  by_contra! e
  obtain ⟨b,hb,hbc⟩ := exists_between e
  exact hb.not_ge (h.backward hd ((lim.eventually_const_lt hbc).mono (fun _ h => h.le)))

theorem diff_limit (h : Rate f s) (hd : 0 ≤ d) {c}
    (lim : Tendsto (fun a => f a - f (a-d)) atTop (𝓝 c)) :
    c = d*s := by
  refine le_antisymm (h.diff_limit_le hd lim) (neg_le_neg_iff.mp ?_)
  rw [← mul_neg]
  exact h.neg.diff_limit_le hd (lim.neg.congr (fun _ => by ring))

open scoped ENNReal

theorem liminf_le (h : Rate f s) (hd : 0 ≤ d) {g : ℝ → ℝ≥0∞}
    (hg : ∀ a, g a ≠ ⊤) (e : ∀ a, (g a).toReal = f a - f (a-d)) :
    liminf g atTop ≤ ENNReal.ofReal (d*s) := by
  by_contra! h'
  obtain ⟨b,hb,hbc⟩ := exists_between h'
  have fin : b ≠ ⊤ := ne_top_of_lt hbc
  refine hb.not_ge ?_
  rw [← ENNReal.ofReal_toReal fin]
  refine ENNReal.ofReal_le_ofReal (h.backward hd ?_)
  filter_upwards [eventually_lt_of_lt_liminf hbc] with a ha
  rw [← e]
  exact ENNReal.toReal_mono (hg a) ha.le

end Rate

end OAI.NumberTheory.Langlands.BlochKato.Section
