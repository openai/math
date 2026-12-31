module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Normalize

/-!
# Tightness under padding
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {A : Chart P} {w : Widths} (K : Kit A w)

namespace Kit
variable {m n : ℕ} {s d : Cost P} {ε r : ℝ}

private theorem factor_tail (hs : Supported m s) (hd : Supported m d)
    (hε : 0 ≤ ε) (hr : 0 < r) {i : Axis} (hi : i ∉ display m) :
    K.factor s d ε r i = ε / r * K.weight i + 1 := by
  have hw := w.pos i
  have hk := K.pos i
  rw [factor, width, Chart.breadth, A.wide_outside w hs hi, A.gw_outside hd hi, add_zero,
    max_eq_left (by positivity)]
  field_simp
  ring

private theorem le_exp_tail (hs : Supported m s) (hd : Supported m d)
    (hmn : m ≤ n) (hε : 0 ≤ ε) (hr : 0 < r) :
    K.rate n s d ε r ≤ Real.exp (ε / r) * K.rate m s d ε r := by
  let t := display n \ display m
  have ht (i) (hi : i ∈ t) := K.factor_tail hs hd hε hr (Finset.mem_sdiff.mp hi).2
  have he := div_nonneg hε hr.le
  have ub : (∏ i ∈ t, K.factor s d ε r i) ≤ Real.exp (ε / r) := by
    rw [Finset.prod_congr rfl ht]
    apply le_trans (Finset.prod_le_prod₀ (fun i _ =>
      add_nonneg (mul_nonneg he (K.pos i).le) zero_le_one) (fun _ _ => Real.add_one_le_exp _))
    rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
    exact mul_le_of_le_one_right he (K.sum _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ub (K.rate_nonneg _ _ _ hr))
  rw [rate_display, rate_display, ← mul_assoc, Finset.prod_sdiff (display_mono hmn)]

theorem integral_pad_upper {I : Band} (hi : I.Pos) {a : ℝ}
    (ha : I.integral (A.density w s d) < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, I.integral (K.rate n s d ε) ≤ a := by
  obtain ⟨m, hs, hd⟩ := ((eventually_supported s).and (eventually_supported d)).exists
  have hc : Continuous (fun ε => Real.exp (ε / I.lo) * I.integral (K.rate m s d ε)) :=
    Continuous.mul (by fun_prop) (K.continuous_integral_rate hi _ _ _)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hε'⟩ := (hpos.and (hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds
    (by simpa [K.integral_zero hs hd hi] using ha)))).exists
  refine ⟨ε, hε, (eventually_ge_atTop m).mono (fun n hn => le_trans ?_ hε'.le)⟩
  rw [← Band.integral_const_mul]
  refine Band.integral_mono (K.continuousOn_rate hi _ _ _ _)
    (continuousOn_const.mul (K.continuousOn_rate hi _ _ _ _)) (fun r hr => ?_)
  exact (K.le_exp_tail hs hd hn hε.le (hi.pos hr)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_left hε.le hi hr.1)) (K.rate_nonneg _ _ _ (hi.pos hr)))

end Kit

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
