module

public import OAI.NumberTheory.HeckeWeil.AR.TitsCone

/-!
# Scalar translations in Tits cones
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Axial X]

namespace Tits

instance : Len (Tits X) := ⟨fun a => len (a 1)⟩

lemma len_eq (a : Tits X) : len a = len (a 1) := rfl

instance : Shift (Tits X) where
  rate := rate X
  shift a r :=
    { path := fun t => shift (a t) (max t 0 * r)
      nonpos := fun _ ht => by simp [a.nonpos ht, ht]
      isRay := by
        refine isRay_of_radial (fun t ht s hs hst => ?_)
        rw [chord_shift, a.at_zero, a.chord_fraction hs hst,
          max_eq_left ht.le, max_eq_left hs, ← mul_assoc _ t, fraction_mul hs hst]
        simp }

@[simp] lemma rate_eq : rate (Tits X) = rate X := rfl

lemma shift_formula (a : Tits X) (r t : ℝ) :
    (shift a r) t = shift (a t) (max t 0 * r) := rfl

lemma shift_apply (a : Tits X) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (shift a r) t = shift (a t) (t * r) := by rw [shift_formula, max_eq_left ht]

instance : Axis (Tits X) where
  rate_nonneg := rate_nonneg (X := X)
  shift_zero a := by ext t; rw [shift_formula, mul_zero, shift_zero]
  shift_shift a r s := by ext t; simp only [shift_formula, shift_shift, mul_add]
  len_zero := len_zero (X := X)
  len_shift a s := by rw [len_eq, shift_apply _ _ zero_le_one, one_mul, len_shift, len_eq, rate_eq]

lemma anchor_apply (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (anchor r : Tits X) t = anchor (t * r) := by
  rw [anchor, anchor, shift_apply _ _ ht, zero_apply]

end Tits

lemma Heads.len {x : ℝ → X} {a} (hx : Heads x a) :
    Tendsto (fun t => len (x t) / t) atTop (𝓝 (len a)) := by
  refine (hx.radial 1).len.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [len_chord, len_zero, fraction_eq zero_le_one ht]
  ring

lemma Heads.shift {x : ℝ → X} {a} (hx : Heads x a) (r : ℝ) :
    Heads (fun t => shift (x t) (t * r)) (shift a r) := by
  unfold Heads at *
  refine hx.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Tits.shift_apply _ _ ht, dist_shift]

lemma Rayed.shift {x : ℝ → X} (hx : Rayed x) (r : ℝ) :
    Rayed (fun t => shift (x t) (t * r)) :=
  (hx.heading.shift r).rayed

namespace Tits

instance : Axial (Tits X) where
  dist_sq_shift a b r := by
    rw [rate_eq]
    apply tendsto_nhds_unique_of_eventuallyEq (((shift a r).tends b).pow 2)
      ((((a.tends b).pow 2).add ((a.heads.len.sub b.heads.len).const_mul _)).add
        tendsto_const_nhds)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [shift_apply _ _ ht.le, div_pow, dist_sq_shift]
    field_simp

instance : AxialCone (Tits X) where

lemma axialSolar_evalOne : AxialSolar (evalOne : Tits X → X) where
  toIsSolar := isSolar_evalOne
  shift a r := by rw [evalOne, shift_apply _ _ zero_le_one, one_mul]; rfl

end OAI.NumberTheory.HeckeWeil.AR.Tits
