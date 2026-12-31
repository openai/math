module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcProbe

/-!
# Detecting the norm with one probe

Complement to `Probe`: take a frequent probe detecting a given nonzero
L² norm, together with eventual estimates at that same probe for
other fields. Useful for showing a probe with certain growth rate exists.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe

set_option autoImplicit false

open MeasureTheory Filter

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]

/-- A probe frequently detects the full L² norm up to a constant;
no regularity assumed (`norm2` vanishes for a nonintegrable squared norm). -/
theorem norm2_detect {μ : ℋ (Measure α)} {f : ℋ (α → E)}
    (hne : Ev (norm2 μ f ≠ 0)) :
    ∃ᶠ z in lProbe μ, ordinary.Dom (norm2 μ f * z.b) ‖f z.x‖ := /-impl-/ by
  intro h
  obtain ⟨u, p, ⟨C, hu⟩, h⟩ := eventually_lProbe.mp h
  obtain ⟨d, hCd⟩ := exists_gt √C
  have hd : 0 ≤ d := (Real.sqrt_nonneg _).trans hCd.le
  have witness : Ev (∃ x, p x ∧ norm2 μ f * √(u x) ≤ d * ‖f x‖) := by
    evt [hne, hu]
    obtain ⟨hn, hi, hc, hp⟩ := hu
    by_contra! small
    apply (hc.trans_lt (Real.lt_sq_of_sqrt_lt hCd)).not_ge
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hne)
    conv_lhs =>
      rw [mul_comm, norm2, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) (hi.const_mul _) ?_
    filter_upwards [hp] with x hx
    simpa only [mul_pow, Real.sq_sqrt (hn x)] using
      pow_le_pow_left₀ (mul_nonneg hd (norm_nonneg _)) (small x hx).le 2
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp witness
  refine h ⟨x, √(u x)⟩ (hx.mono fun hx => ⟨hx.1, le_rfl⟩) ⟨d, ?_⟩
  change Ev (‖norm2 μ f * √(u x)‖ ≤ d * |‖f x‖|)
  evt [hx]
  have hn : 0 ≤ norm2 μ f := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hn (Real.sqrt_nonneg _)),
    abs_of_nonneg (norm_nonneg _)]
  exact hx.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe
