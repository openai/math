module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.Direction
import OAI.NumberTheory.BSD.C04.Face.Basis
import Mathlib.Algebra.Order.Star.Real

/-!
# Capacity at tiny faces via unit tangents
-/

public section

namespace OAI.NumberTheory.BSD.C05.DFace.Direction

variable {ι : Bool → Type} [∀ c, Finite (ι c)]
  {f : DFace ι} {b : Bool} {u : ι b → ℝ} (h : f.Direction b u)

include h

theorem val_color (W) : (f b).val W = (f b).b * W.quad u := by
  let := Fintype.ofFinite (ι b)
  rw [Face.val_dim_one h.dim W h.ne_zero h.orth, h.unit, div_one]

theorem val (W) : f.val W = f.b * (W b).quad u := by
  cases b
  · rw [DFace.val, h.val_color, Face.val_dim_zero (h.dim_other (c := true) (by decide)),
        DFace.b, mul_right_comm]
  · rw [DFace.val, h.val_color, Face.val_dim_zero (h.dim_other (c := false) (by decide)),
        DFace.b, mul_assoc]

theorem pd_iff {W} : f.PD W ↔ 0 < (W b).quad u := by
  have k : f.PD W ↔ (f b).PD (W b) :=
    ⟨fun hpd => hpd b, fun hpd c => by
      rcases eq_or_ne c b with rfl | hne
      · exact hpd
      · exact Face.pd_dim_zero (h.dim_other hne) _⟩
  rw [k, Face.pd_iff_val_pos h.dim, h.val_color, mul_pos_iff_of_pos_left (f b).b_pos]

theorem cap (W) : f.cap W = f.b * max ((W b).quad u) 0 := by
  by_cases hk : f.PD W
  · rw [hk.cap_eq_val, h.val, max_eq_left (h.pd_iff.mp hk).le]
  · rw [cap_of_not hk, max_eq_right (not_lt.mp (h.pd_iff.not.mp hk)), mul_zero]

end OAI.NumberTheory.BSD.C05.DFace.Direction
