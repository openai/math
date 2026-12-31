module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre
import Mathlib.Analysis.Normed.Field.WithAbs

/-!
# Trivially valued rationals for arithmetic thermal rooms
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price

private abbrev disk : AbsoluteValue ℚ ℝ := .trivial

def k := WithAbs disk

@[no_expose] instance : NormedField k := inferInstanceAs (NormedField (WithAbs disk))

def toQ : k ≃+* ℚ := WithAbs.equiv disk

@[expose] def ofQ : ℚ ≃+* k := toQ.symm

@[simp] theorem toQ_ofQ (a) : toQ (ofQ a) = a := toQ.apply_symm_apply _
@[simp] theorem ofQ_toQ (x) : ofQ (toQ x) = x := toQ.symm_apply_apply _

theorem norm_one_of_ne {x : k} (hx : x ≠ 0) : ‖x‖ = 1 :=
  AbsoluteValue.trivial_apply ((map_ne_zero toQ).mpr hx)

theorem norm_le (x : k) : ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with h|h
  · simp [h]
  · exact (norm_one_of_ne h).le

instance : IsUltrametricDist k where
  dist_triangle_max x y z := by
    by_cases h : x = y
    · simp [h]
    · rw [dist_eq_norm, dist_eq_norm, norm_one_of_ne (sub_ne_zero.mpr h)]
      exact (norm_le _).trans (le_max_left ..)

@[expose] def whole : k ≃+* o k where
  toFun x := ⟨x, norm_le x⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_whole (x : k) : (whole x : k) = x := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
