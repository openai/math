module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Market
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps

/-!
# Thin and relative growth from market laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

namespace Market

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- First-order model for triangle rank. -/
def leading (f : Profile G) (τ d e : ℝ) : ℝ :=
  min (d * e) (τ * (d * f.mass + e * f.moment))

variable {N} (h : Market (G := G) N) {f : Profile G} (hf : f.Jordan)
  {τ : ℝ≥0} {d e ε : ℝ}

include h hf

/-- Rescaled growth estimate. -/
theorem growth_scaled (heps : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ≥0) (d e : ℝ), 0 < τ → 0 ≤ d → 0 ≤ e → C * τ ≤ d + e →
      |N (τ • f) d e - leading f τ d e| ≤ ε * τ * (d + e) := by
  obtain ⟨C, k⟩ := h.growth hf _ heps
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun τ d e tp dp ep large => ?_⟩
  have tp' : 0 < (τ : ℝ) := by exact_mod_cast tp
  obtain ⟨d, rfl⟩ : ∃ x, d = (τ:ℝ) * x := ⟨d / τ, (mul_div_cancel₀ d tp'.ne').symm⟩
  obtain ⟨e, rfl⟩ : ∃ x, e = (τ:ℝ) * x := ⟨e / τ, (mul_div_cancel₀ e tp'.ne').symm⟩
  rw [← mul_add, mul_comm (max C 1), mul_le_mul_iff_right₀ tp'] at large
  have eq : leading f τ (τ*d) (τ*e) =
      (τ:ℝ)^2 * min (d * e) (d * f.mass + e * f.moment) := by
    rw [leading, mul_min_of_nonneg _ _ (sq_nonneg (τ:ℝ))]
    congr 1 <;> ring
  rw [h.smul, eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (k d e
    (nonneg_of_mul_nonneg_right dp tp') (nonneg_of_mul_nonneg_right ep tp')
    ((le_max_left ..).trans large)) (sq_nonneg _)).trans_eq ?_
  ring

/-- Thin estimate, uniform even when widths shrink. -/
theorem uniform_thin {R : ℝ} (rp : 0 < R) (heps : 0 < ε) :
    ∀ᶠ τ : ℝ≥0 in 𝓝[>] 0, ∀ d e : ℝ, 0 ≤ d → 0 ≤ e → d + e ≤ R →
      |N (τ • f) d e - leading f τ d e| ≤ ε * τ := by
  obtain ⟨C, cp, k⟩ := h.growth_scaled hf (div_pos heps rp)
  have t : Tendsto (fun τ : ℝ≥0 => C^2 * (τ:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (C^2)
  filter_upwards [self_mem_nhdsWithin, t.eventually (ge_mem_nhds heps)] with τ tp small d e dp ep de
  rcases le_total (C * τ) (d+e) with large | short
  · refine (k τ d e tp dp ep large).trans ((mul_le_mul_of_nonneg_left de
      (by positivity)).trans_eq ?_)
    rw [mul_right_comm, div_mul_cancel₀ _ rp.ne']
  have prod : d * e ≤ ε * τ := calc
    _ ≤ (C * τ) * (C * τ) := mul_le_mul
      ((le_add_of_nonneg_right ep).trans short) ((le_add_of_nonneg_left dp).trans short)
      ep (by positivity)
    _ = C^2 * (τ:ℝ) * τ := by ring
    _ ≤ ε * τ := mul_le_mul_of_nonneg_right small (by positivity)
  have lm : 0 ≤ leading f τ d e :=
    le_min (mul_nonneg dp ep) (mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg dp f.mass_nonneg) (mul_nonneg ep f.moment_nonneg)))
  have up : N (τ • f) d e ≤ d * e := by
    simpa [max_eq_left dp, max_eq_left ep] using h.upper (τ • f) d e
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ lm).trans (up.trans prod),
      (sub_le_self _ (h.nonneg ..)).trans ((min_le_left ..).trans prod)⟩

omit h hf in
private theorem moment_pos (pos : 0 < f.mass) : 0 < f.moment := by
  refine lt_of_le_of_ne f.moment_nonneg fun e => pos.ne' (f.mass_eq_zero_iff.mpr ?_)
  rw [eq_comm, Profile.moment_eq_mass_weight, Profile.mass_eq_zero_iff] at e
  filter_upwards [e] with x hx
  rw [Profile.weight_apply] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'

private theorem tight (τ : ℝ≥0) (dp : 0 ≤ d) (ep : 0 ≤ e)
    (small : d ≤ τ * f.moment ∨ e ≤ τ * f.mass) :
    N (τ • f) d e = leading f τ d e ∧ leading f τ d e = d*e := by
  have lm : leading f τ d e = d*e := by
    apply min_eq_left
    rcases small with ld | le
    · linear_combination e * ld + (τ:ℝ) * d * f.mass_nonneg
    · linear_combination d * le + (τ:ℝ) * e * f.moment_nonneg
  have up := h.upper (τ • f) d e
  rw [max_eq_left dp, max_eq_left ep] at up
  rw [lm]
  refine ⟨le_antisymm up ?_, rfl⟩
  have lo := h.lower (hf.smul τ) d e
  rw [max_eq_left dp, max_eq_left ep, Profile.mass_smul, Profile.moment_smul] at lo
  rcases small with ld | le
  · rwa [max_eq_right (sub_nonpos.mpr ld), zero_mul, sub_zero] at lo
  · rwa [max_eq_right (sub_nonpos.mpr le), mul_zero, sub_zero] at lo

/-- Relative growth as τ/(d+e) tends to zero. -/
theorem growth_relative (pos : 0 < f.mass) (heps : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ≥0) (d e : ℝ), 0 < τ → 0 < d → 0 < e → C * τ ≤ d + e →
      0 < leading f τ d e ∧
      |N (τ • f) d e - leading f τ d e| ≤ ε * leading f τ d e := by
  let m := min f.mass f.moment
  have mom := moment_pos pos
  have mp : 0 < m := lt_min pos mom
  obtain ⟨C, cp, k⟩ := h.growth_scaled hf (half_pos (mul_pos heps mp))
  refine ⟨C, cp, fun τ d e tp dp ep large => ?_⟩
  have tp' : 0 < (τ:ℝ) := by exact_mod_cast tp
  refine ⟨lt_min (by positivity) (by positivity), ?_⟩
  by_cases small : d ≤ τ * f.moment ∨ e ≤ τ * f.mass
  · obtain ⟨en, el⟩ := h.tight hf τ dp.le ep.le small
    rw [en, el, sub_self, abs_zero]
    positivity
  push Not at small
  have l : (d+e)*m ≤ d*f.mass + e*f.moment := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) dp.le)
      (mul_le_mul_of_nonneg_left (min_le_right ..) ep.le)
  refine (k τ d e tp dp.le ep.le large).trans ?_
  rw [show ε * m / 2 * (τ:ℝ) * (d+e) = ε * (τ * ((d+e)*m) / 2) by ring]
  apply mul_le_mul_of_nonneg_left _ heps.le
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l tp'.le)
    (by norm_num)).trans (le_min ?_ (half_le_self (by positivity)))
  linear_combination (d * small.2.le + e * small.1.le)/2

theorem not_below (dp : 0 ≤ d) (wide : f.mass ≤ e) :
    d * f.mass ≤ N f d e := by
  have lo := h.lower hf d e
  have ep := f.mass_nonneg.trans wide
  rw [max_eq_left dp, max_eq_left ep, max_eq_left (sub_nonneg.mpr wide)] at lo
  have k : max (d - f.moment) 0 ≤ d := max_le (sub_le_self _ f.moment_nonneg) dp
  linear_combination lo + mul_le_mul_of_nonneg_right k (sub_nonneg.mpr wide)

/-- Skew growth as d→∞ with e=o(d). -/
theorem growth_skew (heps : 0 < ε) :
    ∃ C, 0 < C ∧ ∃ δ, 0 < δ ∧ ∀ d e : ℝ, C ≤ d → f.mass ≤ e → e ≤ δ * d →
      |N f d e - d * f.mass| ≤ ε * d := by
  have pos := add_pos_of_nonneg_of_pos f.moment_nonneg (half_pos heps)
  obtain ⟨C, k⟩ := h.growth hf _ (half_pos heps)
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, _, div_pos (half_pos heps) pos,
    fun d e long wide skew => ?_⟩
  obtain ⟨cl, dl⟩ := max_le_iff.mp long
  have dp := zero_le_one.trans dl
  have ep := f.mass_nonneg.trans wide
  rw [abs_of_nonneg (sub_nonneg.mpr (h.not_below hf dp wide))]
  have up := (sub_le_sub_left (min_le_right ..) _).trans
    (le_of_abs_le (k _ _ dp ep (cl.trans (le_add_of_nonneg_right ep))))
  rw [div_mul_eq_mul_div, le_div_iff₀ pos] at skew
  linear_combination up + skew

end Market
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
