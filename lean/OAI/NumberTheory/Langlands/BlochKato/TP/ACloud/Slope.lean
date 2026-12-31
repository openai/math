module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Real
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank

/-! Rank law. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X) {a b r : ℝ≥0}

theorem fee_scale (x : A.tame) (hr : 0 < r) (a : ℝ≥0) :
    A.fee (A.act r x) (r*a) = A.fee x a := by
  unfold fee
  congr 1
  ext m
  change ((E.of m • A.act r x : A.tame):X) ∈ A.ball _ ↔ _
  rw [A.smul_act, A.act_mem_iff hr]
  rfl

theorem h_le_scaled (hr : 0 < r) :
    E.h (A.ball a) (A.ball b) ≤ E.h (A.ball (r*a)) (A.ball (r*b)) := by
  rw [E.h_le]
  intro x hx
  let u : A.tame := ⟨x, A.bounded hx⟩
  rw [show E.cost _ = _ from (A.fee_scale u hr b).symm]
  exact E.le_h ((A.act_mem_iff hr u a).mpr hx) _

theorem h_scale (hr : 0 < r) (a b : ℝ≥0) :
    E.h (A.ball (r*a)) (A.ball (r*b)) = E.h (A.ball a) (A.ball b) := by
  refine le_antisymm ((A.h_le_scaled (inv_pos.mpr hr)).trans ?_) (A.h_le_scaled hr)
  simp [inv_mul_cancel_left₀ hr.ne']

theorem h_mul (hr : 0 < r) (a) :
    E.h (A.ball (r*a)) (A.ball r) = A.H a := by
  simpa [H] using A.h_scale hr a 1

theorem h_eq (ha : 0 < a) (b) :
    E.h (A.ball b) (A.ball a) = A.H (b / a) := by
  rw [← A.h_mul ha, mul_div_cancel₀ _ ha.ne']

theorem H_mono : Monotone A.H := fun _ _ h => E.h_mono (A.mono h) .rfl

theorem H_small (ha : a ≤ 1) : A.H a = 0 := (A.stable _).h_subset (A.mono ha)

theorem H_mul (a b) : A.H (a*b) ≤ A.H a + A.H b := by
  rcases eq_or_ne a 0 with rfl|hne
  · simp
  rw [add_comm, ← A.h_mul (pos_iff_ne_zero.mpr hne) b]
  exact (A.stable _).h_triangle ..

theorem rank_mul (b : ℝ) :
    A.rank * .ofReal b ≤ A.H (amp b) := rate_mul_le (f := fun t => A.H (amp t)) b

theorem H_lower (a) : A.rank * .ofReal (Real.log (a:ℝ≥0)) ≤ A.H a := by
  rcases eq_or_ne a 0 with rfl|hne
  · simp
  simpa only [amp_log (pos_iff_ne_zero.mpr hne)] using A.rank_mul (Real.log a)

theorem tendsto_rank :
    Tendsto (fun b => A.H (amp b) / .ofReal b) atTop (𝓝 A.rank) :=
  tendsto_rate (f := fun b => A.H (amp b))
    (A.H_mono.comp amp_strictMono.monotone) (fun _ _ => by rw [amp_add]; apply H_mul)

theorem H_fin (hf : A.rank ≠ ∞) (a) : A.H a ≠ ∞ := by
  obtain ⟨b,h,j,k⟩ := ((A.tendsto_rank.eventually (gt_mem_nhds hf.lt_top)).and
    ((eventually_ge_atTop (Real.log ((a+1:ℝ≥0) : ℝ))).and (eventually_gt_atTop 0))).exists
  have ha : a ≤ amp b := calc
    a ≤ a+1 := le_self_add
    _ ≤ amp b := by
      simpa only [amp_log (show 0 < a+1 by positivity)] using amp_strictMono.monotone j
  exact ne_top_of_le_ne_top
    ((ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr k).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp h).ne_top (A.H_mono ha)

theorem finite_iff (ha : 1 < a) : A.rank ≠ ∞ ↔ A.H a ≠ ∞ := by
  refine ⟨fun h => A.H_fin h _, fun h => ?_⟩
  intro e
  apply h
  have : 0 < Real.log (a:ℝ) := Real.log_pos (by exact_mod_cast ha)
  apply top_unique
  simpa [e, ENNReal.top_mul (ENNReal.ofReal_pos.mpr this).ne'] using A.H_lower a

theorem tendsto_power (ha : 1 < a) :
    Tendsto (fun n : ℕ => A.H (a^n) / n) atTop
      (𝓝 (A.rank * .ofReal (Real.log (a:ℝ)))) := by
  have h0 : 0 < (a:ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans ha)
  have h : 0 < Real.log (a:ℝ) := Real.log_pos (by exact_mod_cast ha)
  have hv : ENNReal.ofReal (Real.log (a:ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr h).ne'
  have t : Tendsto (fun n : ℕ => (n:ℝ) * Real.log a) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h
  refine (ENNReal.Tendsto.mul (A.tendsto_rank.comp t)
    (Or.inr ENNReal.ofReal_ne_top) tendsto_const_nhds (Or.inl hv)).congr' ?_
  filter_upwards with n
  have e : amp (n*Real.log a) = a^n := by
    apply NNReal.eq
    change Real.exp _ = _
    rw [Real.exp_nat_mul, Real.exp_log h0, NNReal.coe_pow]
  simp only [Function.comp_apply, e]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ← ENNReal.mul_div_right_comm, ENNReal.mul_div_mul_right _ _ hv ENNReal.ofReal_ne_top]

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
