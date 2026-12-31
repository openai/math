module

public import OAI.NumberTheory.Langlands.Digit.Geometry.Distance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Triangle for digit lattice distance

Supplement for P1 (`T:digits`). Although in realized settings triangle is
automatic by distance preservation, one can also see it directly: the gap
triangle applies to any splitting of the shift, so allocate the shift
proportionally to (slightly overestimated) distances. Works in the abstract
axioms for digit lattice geometry.
-/

namespace OAI.NumberTheory.Langlands.Digit.Geometry

open MeasureTheory Set

variable {X : Type} (g : Geometry X)

private noncomputable def both (x y : X) (t : ℝ) :=
  g.gap (g.delta t x) y + g.gap (g.delta t y) x

variable [Lattice X] [g.Laws] {x y z : X} {a b : ℝ}

private theorem i_both (hx : g.valid x) (hy : g.valid y) (ha : 0 < a) :
    IntegrableOn (fun t => g.both x y (a * t)) (Ioi 0) := by
  rw [integrableOn_Ioi_comp_mul_left_iff _ _ ha]
  exact (g.integrableOn_gap_delta hx hy _).add (g.integrableOn_gap_delta hy hx _)

omit [Lattice X] [g.Laws] in
private theorem budget (ha : 0 < a) :
    √(g.dSq x y) ≤ a ↔ ∫ t in Ioi (0 : ℝ), g.both x y (a * t) ≤ a / 2 := by
  rw [Real.sqrt_le_iff, and_iff_right ha.le, integral_comp_mul_left_Ioi _ _ ha, mul_zero,
    smul_eq_mul, inv_mul_le_iff₀ ha, ← mul_div_assoc, le_div_iff₀' (by norm_num : (0 : ℝ) < 2),
    sq]
  rfl

private theorem via (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) (s t : ℝ) :
    g.gap (g.delta (s + t) x) z ≤ g.gap (g.delta s x) y + g.gap (g.delta t y) z := by
  have h := g.gap_triangle (g.valid_delta (s + t) hx) (g.valid_delta t hy) hz
  rwa [g.gap_shift hx hy, add_sub_cancel_right] at h

private theorem via_dist (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (ha : √(g.dSq x y) < a) (hb : √(g.dSq y z) < b) : √(g.dSq x z) ≤ a + b := by
  have ha₀ := (Real.sqrt_nonneg _).trans_lt ha
  have hb₀ := (Real.sqrt_nonneg _).trans_lt hb
  have hab := add_pos ha₀ hb₀
  rw [g.budget hab, add_div]
  apply le_trans _ (add_le_add ((g.budget ha₀).mp ha.le) ((g.budget hb₀).mp hb.le))
  have i := g.i_both hx hy ha₀
  have j := g.i_both hy hz hb₀
  rw [← integral_add i j]
  refine integral_mono (g.i_both hx hz hab) (i.add j) ?_
  intro t
  simp only [add_mul, both]
  have h := g.via hz hy hx (b * t) (a * t)
  rw [add_comm (b * t)] at h
  linarith only [g.via hx hy hz (a * t) (b * t), h]

public theorem sqrt_dSq_triangle (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) :
    √(g.dSq x z) ≤ √(g.dSq x y) + √(g.dSq y z) := by
  refine le_of_forall_pos_le_add (fun ε h => ?_)
  rw [← add_halves ε, add_add_add_comm]
  have := half_pos h
  exact g.via_dist hx hy hz (lt_add_of_pos_right _ this) (lt_add_of_pos_right _ this)

end OAI.NumberTheory.Langlands.Digit.Geometry
