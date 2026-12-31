module

public import OAI.NumberTheory.Langlands.EN.Batch
public import OAI.NumberTheory.Langlands.EN.Splice
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Batch for a splice of rates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN.Splice

inductive Index
  | left | right | total

@[reducible] def triple {X : Type*} (x y z : X) : Index → X
  | .left => x
  | .right => y
  | .total => z

variable {K : LabelKit} {G H J : Geo K} (P : Splice G H J) {A : Lab K}

-- As in interp_tens.
lemma interp_join_aux (x x' : State G A) (y y' : State H A) (t : ℝ) :
    P.join (interp x x' t) (interp y y' t) = interp (P.join x y) (P.join x' y') t := by
  rw [← interp_clamp, ← interp_clamp y, ← interp_clamp (P.join x y)]
  have ht := le_max_left 0 (min t 1)
  have ht' := max_le zero_le_one (min_le_right t 1)
  refine eq_interp ht ht' ?_ ?_
  · apply le_of_sq_le_sq _ (mul_nonneg ht dist_nonneg)
    rw [P.dist_join, mul_pow, P.dist_join, dist_interp_left _ _ ht ht',
      dist_interp_left _ _ ht ht', mul_pow, mul_pow, mul_add]
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr ht') dist_nonneg)
    rw [P.dist_join, mul_pow, P.dist_join, dist_interp_right _ _ ht ht',
      dist_interp_right _ _ ht ht', mul_pow, mul_pow, mul_add]

def batch : Batch (triple G H J) where
  mark x := P.join (x .left) (x .right) = x .total
  bound {A x} _ := by
    let d i := dist (x i) 0
    refine ⟨max (d .left) (max (d .right) (d .total)), fun i => ?_⟩
    cases i
    · exact le_max_left ..
    · exact le_max_of_le_right (le_max_left ..)
    · exact le_max_of_le_right (le_max_right ..)
  closed {A x} h := by
    apply dist_eq_zero.mp
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) dist_nonneg
    obtain ⟨y,hy,b⟩ := h (ε/3) (by positivity)
    have e : dist (P.join (x .left) (x .right)) (P.join (y .left) (y .right)) ≤ 2 * (ε/3) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [P.dist_join]
      refine (add_le_add (pow_le_pow_left₀ dist_nonneg (b .left) 2)
        (pow_le_pow_left₀ dist_nonneg (b .right) 2)).trans ?_
      nlinarith [sq_nonneg ε]
    rw [hy] at e
    exact (dist_triangle_right _ _ (y .total)).trans
      ((add_le_add e (b .total)).trans (by linarith))
  zero := P.join_zero
  push e _ h := (P.join_push e _ _).trans (congrArg _ h)
  tens hx hy := (P.join_tens ..).trans (congrArg₂ _ hx hy)
  interp t _ _ hx hy := (interp_join_aux ..).trans (congrArg₂ (fun x y => interp x y t) hx hy)
  warm t _ hx := (P.join_warm ..).trans (congrArg (warm · t) hx)
  split hx := by
    dsimp only
    rw [← hx, P.split_join]
    exact ⟨rfl,rfl⟩

def orbit (x : State G A) (y : State H A) : (i : Index) → State (triple G H J i) A
  | .left => x
  | .right => y
  | .total => P.join x y

lemma mark_orbit (x : State G A) (y : State H A) :
    P.batch.mark (P.orbit x y) := rfl

end OAI.NumberTheory.Langlands.EN.Splice
