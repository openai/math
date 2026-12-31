module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Floor

/-!
# The profile estimate in relative units
Variant of Paper 9 sr:intro:relative.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Admiss

open _root_.MeasureTheory Filter

variable {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]
  {R : Spectrum ι} {K : ℝ} {z : ℕ → Shot R K} {ρ i b : ℝ}
  (h : Admiss ρ i atTop z) (pw : Pointwise R b) (hK : 0 < K) (hb : 0 < b)

include h pw hK hb

theorem relative_trace : |i/b - 1| ≤ √((b-ρ) / b) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  field_simp
  exact h.deficit pw hK hb.le

theorem relative :
    ∀ r, (b-ρ)/b + 2 * √((b-ρ)/b) < r →
      ∀ᶠ n in atTop, (∫ p, |4/b * (z n).field p - profile p.1 p.2| ∂law2) ≤ r := by
  let a := i/b - 1
  let c := i^2/(4*b)
  let w := √((b-ρ)/b)
  have gap : |4/b * c - 1| ≤ (i-b)^2 / b / b + 2*w := by
    have id : 4/b * c - 1 = (i-b)^2 / b / b + 2*a := by
      unfold c a
      field_simp
      ring
    rw [id]
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (i-b)^2 / b / b),
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    gcongr
    exact h.relative_trace pw hK hb
  intro r hr
  filter_upwards [h.stability pw hK hb ((div_lt_iff₀ hb).mp (lt_sub_iff_add_lt.mpr hr))]
    with n he
  calc
    _ ≤ ∫ p, (4/b * |(z n).field p - c * profile p.1 p.2| +
        |4/b*c - 1| * profile p.1 p.2) ∂law2 := by
      refine integral_mono (((z n).field_integrable.const_mul _).sub
        profile_integrable).abs
        ((((z n).field_integrable.sub (profile_integrable.const_mul _)).abs.const_mul _).add
          (profile_integrable.const_mul _)) (fun p ↦ ?_)
      rw [show 4/b * (z n).field p - profile p.1 p.2 =
        (4/b) * ((z n).field p - c * profile p.1 p.2) +
          (4/b*c-1) * profile p.1 p.2 by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4/b),
        abs_mul _ (profile ..), abs_of_pos (profile_pos ..)]
    _ = (4/b) * error (z n) c + |4/b*c - 1| := by
      rw [integral_add _ (profile_integrable.const_mul _),
        integral_const_mul, integral_const_mul, profile_integral, mul_one]
      · rfl
      exact ((z n).field_integrable.sub (profile_integrable.const_mul _)).abs.const_mul _
    _ ≤ _ := by
      have het := (div_le_iff₀ hb).mpr he
      linear_combination gap + het

end OAI.NumberTheory.Langlands.BlochKato.SR.Admiss
