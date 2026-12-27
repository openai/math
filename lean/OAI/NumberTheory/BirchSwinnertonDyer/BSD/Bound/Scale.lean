module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs

/-! # Auxiliary scale

`scale` sets a unit for log cost and log size in uniform estimates.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

noncomputable def scale (t : ℝ) : ℝ := max 1 t

theorem one_le_scale (t : ℝ) : 1 ≤ scale t := le_max_left ..

theorem le_scale (t : ℝ) : t ≤ scale t := le_max_right ..

theorem scale_pos (t : ℝ) : 0 < scale t := lt_of_lt_of_le zero_lt_one (one_le_scale t)

@[simp] theorem scale_zero : scale 0 = 1 := max_eq_left zero_le_one

@[simp] theorem scale_one : scale 1 = 1 := max_eq_left le_rfl

@[simp] theorem scale_of_one_le {t : ℝ} (ht : 1 ≤ t) : scale t = t := max_eq_right ht

open Lean Meta Qq Mathlib.Meta.Positivity in
@[positivity scale _]
meta def scalePos : PositivityExt where
  eval {u α} _zα pα? e := match pα? with
    | none => pure .none
    | some _ => do
      match u, α, e with
      | 0, ~q(ℝ), ~q(scale $x) =>
        assertInstancesCommute
        pure (.positive q(scale_pos $x))
      | _, _, _ => throwError "not scale"

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
