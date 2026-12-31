module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Clock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Scale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Blocks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Tail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Curvature via rank splitting on the clock

Proof of `CurveTheorem`. For the chosen scale (see `approx`), `weighted_split` has
simultaneously small rank error and small total cost (weight). Every term of that code has
`O(n)` active copies, hence lies in one of boundedly many bins for which we can use stack
bounds via lookup (see `blocks_tail`). This gives exponential tail bounds for the motion
Gaussian by the rank bound. The quadratic rate then constrains the variance.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Filter Real
open scoped Topology

public theorem curveTheorem : CurveTheorem := by
  intro ι I d _ _ _ _ g l n J S T _ _ _ small v w e H hg hw t ht he
  classical
  let (i : I) := Fintype.ofFinite (J i)
  let := Fintype.ofFinite ι
  let r := Finset.univ.sup fun i => Nat.card (d i)
  have hd (i : ι) : Nat.card (d i) ≤ 2 ^ r :=
    le_trans (show Nat.card (d i) ≤ r from Finset.le_sup (f := fun i => Nat.card (d i))
      (Finset.mem_univ i)) Nat.lt_two_pow_self.le
  let L := log (cosh t)
  have hL : 0 < L := log_pos (one_lt_cosh.mpr ht.ne')
  let D := L + (r * Nat.card ι + 1 : ℝ) * log 2
  suffices v * t ^ 2 ≤ (w * t ^ 2) ^ 2 by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    exact this.trans_eq (by ring)
  refine tail_compare (c := w * (8 + D)) (frequently_atTop.mpr ?_)
  intro A
  obtain ⟨a, ha, c, hc⟩ := approx H.tendsto H.card_J hg
    (show 1 ≤ max 1 A from le_max_left _ _) t
  have ha0 : 0 < a := zero_lt_one.trans_le ((le_max_left _ _).trans ha)
  have hD : 0 ≤ D := by unfold D; have : 0 < log 2 := log_pos (by norm_num); positivity
  refine ⟨a, (le_max_right _ _).trans ha, by positivity, ?_⟩
  have hLexp : exp L = cosh t := exp_log (cosh_pos _)
  rw [show w * t ^ 2 * a + w * (8 + D) =
      w * ((a * t ^ 2 + 8) + L + (r * Nat.card ι + 1) * log 2) by unfold D; ring]
  apply blocks_tail H (c := c) hg hd hL (by positivity) hw he
  rwa [hLexp]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
