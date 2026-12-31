module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Rates for monotone subadditive functions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

/-- Fekete rate on the positive reals. -/
def rate (f : ℝ → ℝ≥0∞) := ⨅ t > 0, f t / ENNReal.ofReal t

variable {f : ℝ → ℝ≥0∞}

theorem rate_le {t : ℝ} (ht : 0 < t) : rate f ≤ f t / .ofReal t := iInf₂_le t ht

theorem rate_mul_le (t : ℝ) : rate f * .ofReal t ≤ f t := by
  rcases le_or_gt t 0 with h|h
  · simp [ENNReal.ofReal_of_nonpos h]
  · exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr h).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp (rate_le h)

theorem tendsto_rate (mono : Monotone f)
    (sub : ∀ x y, f (x+y) ≤ f x + f y) :
    Tendsto (fun x => f x / .ofReal x) atTop (𝓝 (rate f)) := by
  refine tendsto_order.mpr ⟨fun y hy =>
    (eventually_gt_atTop 0).mono (fun x hx => hy.trans_le (rate_le hx)), ?_⟩
  intro y hy
  simp only [rate, iInf_lt_iff] at hy
  obtain ⟨t,ht,hy⟩ := hy

  have nt : f t ≠ ∞ :=
    ((ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hy).ne_top
  have lim : Tendsto (fun x =>
      f t / ENNReal.ofReal t + f t / ENNReal.ofReal x) atTop
      (𝓝 (f t / ENNReal.ofReal t)) := by
    simpa using tendsto_const_nhds (x := f t / ENNReal.ofReal t) |>.add
      (ENNReal.Tendsto.div tendsto_const_nhds (Or.inr (by simp))
        ENNReal.tendsto_ofReal_atTop (Or.inr nt))
  filter_upwards [eventually_gt_atTop 0, lim.eventually (gt_mem_nhds hy)] with x hx hx'
  refine lt_of_le_of_lt ?_ hx'
  rw [ENNReal.div_le_iff ((ENNReal.ofReal_pos.mpr hx).ne')
    (ENNReal.ofReal_ne_top), add_mul, ENNReal.div_mul_cancel
      (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top]
  let n := ⌊x/t⌋₊
  have h (m : ℕ) : f (m*t + t) ≤ m * f t + f t := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
      exact (sub ..).trans (add_le_add_left ih _)
  have xm : x ≤ n*t+t := by
    have := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (x/t))
    simpa [add_mul] using this.le
  refine (mono xm).trans ((h n).trans (add_le_add_left ?_ _))

  have hn : (n:ℝ≥0∞) ≤ ENNReal.ofReal (x/t) := by
    simpa using ENNReal.ofReal_le_ofReal (Nat.floor_le (div_nonneg hx.le ht.le))
  refine (mul_le_mul_left hn _).trans ?_
  rw [ENNReal.ofReal_div_of_pos ht, div_eq_mul_inv, div_eq_mul_inv]
  exact le_of_eq (by ac_rfl)
end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
