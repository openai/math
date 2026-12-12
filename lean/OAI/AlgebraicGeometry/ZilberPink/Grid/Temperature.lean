module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Rounding
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Digit
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Region

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

abbrev Temp [M : World] := ★ Therm

namespace Temp

variable [M : World]

@[implicit_reducible] def lo (t : Temp) : ★ ℝ := ☆(t.l)
@[implicit_reducible] def hi (t : Temp) : ★ ℝ := ☆(t.u)
@[implicit_reducible] def width (t : Temp) : ★ ℝ := ☆(t.width)

/-- Factoring out the cap width. `zoom (t.unit ρ)` applies to raw lengths. -/
@[implicit_reducible] def unit (ρ : ★ ℝ) (t : Temp) := t.width * ρ

variable [Arith M]

structure Good (t : Temp) : Prop where
  pos : 0 < trim t.width
  limited : Limited t.width

namespace Good

variable {t : Temp}

lemma not_tiny (h : t.Good) : ¬ Tiny t.width := mt trim_zero_iff.mpr h.pos.ne'
lemma width_pos (h : t.Good) : 0 < t.width :=
  lt_of_not_ge fun u => h.pos.not_ge (by simpa using trim_mono u)
lemma huge {ρ : ★ ℝ} (h : t.Good) (r : Huge ρ) : Huge (t.unit ρ) := by
  rw [unit,mul_comm]
  exact r.mul_not_tiny h.not_tiny h.width_pos.le

lemma zoom_unit_zero {ρ x : ★ ℝ} (h : t.Good) :
    zoom (t.unit ρ) x = 0 ↔ Tiny (x / ρ) := by
  rw [zoom_zero_iff,unit,mul_comm,← div_div]
  refine ⟨fun p => ?_, fun p => p.div h.not_tiny⟩
  simpa [div_mul_cancel₀ _ h.width_pos.ne'] using p.mul_limited h.limited

lemma zoom_width_mul (h : t.Good) (ρ x : ★ ℝ) :
    zoom (t.unit ρ) (t.width * x) = zoom ρ x := by
  rw [zoom_apply,unit,mul_div_mul_left _ _ h.width_pos.ne',zoom_apply]

end Good
end Temp

end OAI.AlgebraicGeometry.ZilberPink.Grid
