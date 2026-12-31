module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.LocalLayer.Insert
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithmeticWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle

/-!
# Layering the arithmetic reduction windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata.LocalLayer

open scoped Ac NNReal
open Arith

variable {R : Arith} (v : R.Place) (A B : R.Bundle) {d e : ℝ≥0}

theorem lift_len (t : ℝ≥0) (h : t + d ≤ e) (p q : Subobject v A d) :
    v.len (lift v A t h p).obj - v.len (lift v A t h q).obj =
      v.len p.obj - v.len q.obj := by
  have key :
      rk (v.grow 0 e A (lift v A t h p)) - rk (v.grow 0 e A (lift v A t h q)) =
      rk (v.grow 0 d A p) - rk (v.grow 0 d A q) := by
    rw [grow_lift, grow_lift, rk_shift, rk_shift, add_sub_add_right_eq_sub]
  simpa only [v.rank_grow, add_sub_add_left_eq_sub] using key

theorem lift_len_eval (r : v.Eval) (t : ℝ≥0) (h : t + d ≤ e)
    (p q : Subobject v A d) :
    r.len (lift v A t h p).obj - r.len (lift v A t h q).obj =
      r.len p.obj - r.len q.obj := by
  have key :
      r.value (v.grow 0 e A (lift v A t h p)) - r.value (v.grow 0 e A (lift v A t h q)) =
      r.value (v.grow 0 d A p) - r.value (v.grow 0 d A q) := by
    rw [grow_lift, grow_lift, r.value_shift, r.value_shift, add_sub_add_right_eq_sub]
  simpa only [r.value_grow, add_sub_add_left_eq_sub] using key

variable {v} (s : Specialization v) [s.Good]

theorem lift_sp (t : ℝ≥0) (h : t + d ≤ e) (p : A.Cut) :
    lift v A t h (s.sp 0 d A p) =
      (s.sp 0 e A p ⊓ lift v A t h ⊤) ⊔ lift v A t h ⊥ := by
  apply grow_inj
  rw [v.grow_sup, v.grow_inf, grow_lift, grow_top, grow_bot]
  change shift (s.strip 0 d A p) t =
    s.strip 0 e A p ⊓ v.scalarLat A (d + (t : ℝ)) ⊔ v.scalarLat A t
  rw [s.shift_strip, zero_add]
  have e1 : 0 ≤ d + (t : ℝ) := add_nonneg d.coe_nonneg t.coe_nonneg
  have e2 : d + (t : ℝ) ≤ e := by rw [add_comm]; exact h
  rw [s.strip_inf_scalar e1 e2, s.strip_sup_scalar t.coe_nonneg
    (le_add_of_nonneg_left d.coe_nonneg)]

theorem time_le (r t : ℝ≥0) (h : t + d ≤ e) : t*r + d*r ≤ e*r := by
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right h zero_le

section Timing
variable (v)

def insert (r t : ℝ≥0) (h : t + d ≤ e) :
    Subobject v A (d*r) → Subobject v A (e*r) :=
  lift v A (t*r) (time_le (d := d) r t h)

theorem insert_id (r : ℝ≥0) (h : 0 + d ≤ d) (p : Subobject v A (d*r)) :
    insert v A r 0 h p = p := by
  apply grow_inj
  simp only [insert, grow_lift, zero_mul, NNReal.coe_zero, shift_zero]

theorem insert_seq {w} (r s t : ℝ≥0) (h : t + d ≤ e) (k : s + e ≤ w)
    (l : s + t + d ≤ w) (p : Subobject v A (d*r)) :
    insert v A r s k (insert v A r t h p) = insert v A r (s + t) l p := by
  apply grow_inj
  simp only [insert, grow_lift, shift_shift, add_mul, NNReal.coe_add]
  rw [add_comm]

theorem ends {w} (r : ℝ≥0) (h : d + e = w) (h₀ : 0 + d ≤ w) :
    insert v A r 0 h₀ ⊥ = ⊥ ∧ insert v A r d h.le ⊤ = ⊤ ∧
    insert v A r 0 h₀ ⊤ = insert v A r d h.le ⊥ := by
  refine ⟨?_, ?_, ?_⟩ <;> apply grow_inj <;> unfold insert
  · rw [grow_bot, v.grow_bot, min_eq_left (w*r).coe_nonneg, zero_mul]; rfl
  · rw [grow_top, v.grow_top, add_comm, ← NNReal.coe_add, ← add_mul, h]
  · rw [grow_top, grow_bot, zero_mul, NNReal.coe_zero, add_zero]

end Timing

theorem lift_gap (t : ℝ≥0) (h : t + d ≤ e) (p q : Subobject v A d) :
    v.len (lift v A t h p).obj - v.len (lift v A t h p ⊓ lift v A t h q).obj =
      v.len p.obj - v.len (p ⊓ q).obj := by rw [← lift_inf, lift_len]

theorem lift_gap_eval (r : v.Eval) (t : ℝ≥0) (h : t + d ≤ e) (p q : Subobject v A d) :
    r.len (lift v A t h p).obj - r.len (lift v A t h p ⊓ lift v A t h q).obj =
      r.len p.obj - r.len (p ⊓ q).obj := by rw [← lift_inf, lift_len_eval]

/-- Windows of duration d times speed. -/
@[instance_reducible]
def layer (ha : 0 < A.rank) (r : ℝ≥0) : Layer (A.unitPP ha) where
  atDepth d := s.arrayWindow 0 (d*r : ℝ≥0) A ha
  lift t h a := insert v (A.array a) r t h
  lift_gap {d} _ t h a := lift_gap (A.array a) _ (time_le (d := d) r t h)
  lift_mid {d} _ t h a := lift_mid v (A.array a) _ (time_le (d := d) r t h)
  lift_sp {d} _ t h a := lift_sp (A.array a) s _ (time_le (d := d) r t h)
  lift_map {d} _ t h a b f :=
    lift_push v (A.array a) (A.array b) _ (time_le (d := d) r t h) (A.arrays.map f)
  lift_id h a := insert_id v (A.array a) r h
  lift_seq u t h k l a := insert_seq v (A.array a) r u t h k l
  lift_ends h k a := ends v (A.array a) r h k

end Strata.LocalLayer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
