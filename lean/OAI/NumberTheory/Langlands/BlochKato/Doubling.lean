module

public import OAI.NumberTheory.Langlands.BlochKato.Repeat
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Repetition identities -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K} (d : PosReal) {n m : ℕ}

theorem repScale_succ_sq (n) : repScale d (n+1)^2 = repScale d n ^ 2 / 2 := by
  rw [repScale_succ, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]

theorem repScale_rate (G : Geo K) (A : Lab K) (n) :
    repScale d n ^ 2 * rate G (rep n A) = d.val ^ 2 * rate G A := by
  induction n with
  | zero => rw [repScale_zero]; rfl
  | succ n ih =>
    change _ * rate G (prod (rep n A) (rep n A)) = _
    rw [rate_prod, ← ih, repScale_succ_sq]
    ring

variable (x y : State G (rep n A))

theorem repScale_lon :
    repScale d (n+1)^2 * lon (repNext x) = repScale d n ^ 2 * lon x := by
  change _ * lon (x ⊗ₑ x) = _
  rw [lon_tens, repScale_succ_sq]
  ring

theorem repScale_dist :
    repScale d (n+1) * dist (repNext x) (repNext y) = repScale d n * dist x y := by
  apply (sq_eq_sq₀ (mul_nonneg (repScale_pos ..).le dist_nonneg)
    (mul_nonneg (repScale_pos ..).le dist_nonneg)).mp
  change (_ * dist (x ⊗ₑ x) (y ⊗ₑ y)) ^ 2 = _
  rw [mul_pow, dist_tens_sq, repScale_succ_sq]
  ring

theorem repScale_lon_further (h : n ≤ m) :
    repScale d m ^ 2 * lon (repFurther x m) = repScale d n ^ 2 * lon x := by
  induction m, h using Nat.le_induction with
  | base => rw [repFurther_self]
  | succ m h ih => rw [repFurther_succ _ h, repScale_lon, ih]

theorem repScale_dist_further (h : n ≤ m) :
    repScale d m * dist (repFurther x m) (repFurther y m) = repScale d n * dist x y := by
  induction m, h using Nat.le_induction with
  | base => rw [repFurther_self, repFurther_self]
  | succ m h ih => rw [repFurther_succ _ h, repFurther_succ _ h, repScale_dist, ih]

theorem repNext_push (e : Gate A B) :
    repNext (push ((rep n).gate e) x) = push ((rep (n+1)).gate e) (repNext x) :=
  (push_prod ((rep n).gate e) ((rep n).gate e) x x).symm

theorem repNext_tens (z : State G (rep n B)) :
    repNext (repTens x z) = repTens (repNext x) (repNext z) := by
  let f := (rep n).mul A B
  change push f (x ⊗ₑ z) ⊗ₑ push f (x ⊗ₑ z) =
    push ((Gate.shuffle _ _ _ _).trans (f.prod f)) ((x ⊗ₑ x) ⊗ₑ (z ⊗ₑ z))
  rw [push_trans, push_shuffle, push_prod]

theorem repFurther_push (e : Gate A B) (h : n ≤ m) :
    repFurther (push ((rep n).gate e) x) m = push ((rep m).gate e) (repFurther x m) := by
  induction m, h using Nat.le_induction with
  | base => rw [repFurther_self, repFurther_self]
  | succ m h ih => rw [repFurther_succ _ h, repFurther_succ _ h, ih, repNext_push]

theorem repFurther_tens (z : State G (rep n B)) (h : n ≤ m) :
    repFurther (repTens x z) m = repTens (repFurther x m) (repFurther z m) := by
  induction m, h using Nat.le_induction with
  | base => rw [repFurther_self, repFurther_self, repFurther_self]
  | succ m h ih =>
    rw [repFurther_succ _ h, repFurther_succ _ h, repFurther_succ _ h, ih, repNext_tens]

theorem repFurther_warm (t) (h : n ≤ m) :
    repFurther (warm x t) m = warm (repFurther x m) t := by
  induction m, h using Nat.le_induction with
  | base => rw [repFurther_self, repFurther_self]
  | succ m h ih =>
    rw [repFurther_succ _ h, repFurther_succ _ h, ih]
    exact (warm_tens ..).symm

theorem repFurther_zero (G : Geo K) (A : Lab K) (h : n ≤ m) :
    repFurther (0 : State G (rep n A)) m = 0 := by
  induction m, h using Nat.le_induction with
  | base => rw [repFurther_self]
  | succ m h ih =>
    rw [repFurther_succ _ h, ih]
    exact zero_tens_zero ..

theorem repFurther_next (h : n+1 ≤ m) :
    repFurther (repNext x) m = repFurther x m := by
  induction m, h using Nat.le_induction with
  | base => rw [repFurther_self, repFurther_succ _ le_rfl, repFurther_self]
  | succ m h ih => rw [repFurther_succ _ h, repFurther_succ _ (by omega : n ≤ m), ih]

end OAI.NumberTheory.Langlands.BlochKato
