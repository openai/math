module

public import OAI.NumberTheory.Langlands.Charges
public import OAI.NumberTheory.Langlands.Degree.Capacity
import Mathlib.Tactic.Linarith

/-!
# Capacity under penalties
-/

public section

namespace OAI.NumberTheory.Langlands.Degree

open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L)

theorem capacity_mono_degree (E : Degree L) (a : L) (v : ℝ)
    (h : ∀ x ≤ a, D x ≤ E x) :
    D.capacity a v ≤ E.capacity a v :=
  D.capacity_le fun x hx => (add_le_add (h x hx) le_rfl).trans (E.reward_le_capacity v hx)

theorem penalize_reward (a : L) (c : ℝ≥0) (v : ℝ) (x : L) :
    (D.penalize a c).reward v x = D.reward v x + ↑(-(c * gap x a)) := by
  rw [reward, reward, penalize_apply]
  exact add_right_comm ..

theorem penalize_apply_of_le {x a : L} (hx : x ≤ a) (c : ℝ≥0) :
    D.penalize a c x = D x := by
  rw [penalize_apply, gap_eq_zero.mpr hx, mul_zero, neg_zero, EReal.coe_zero, add_zero]

theorem capacity_penalize_of_le {x a : L} (hx : x ≤ a) (c : ℝ≥0) (v : ℝ) :
    (D.penalize a c).capacity x v = D.capacity x v :=
  le_antisymm
    (capacity_mono_degree _ _ _ _ fun _ h => (D.penalize_apply_of_le (h.trans hx) c).le)
    (capacity_mono_degree _ _ _ _ fun _ h => (D.penalize_apply_of_le (h.trans hx) c).ge)

theorem le_capacity_penalize (a : L) (c : ℝ≥0) (x : L) (v : ℝ) :
    D.capacity (x ⊓ a) v ≤ (D.penalize a c).capacity x v := by
  rw [← D.capacity_penalize_of_le (a := a) inf_le_right c]
  exact capacity_mono _ inf_le_left _

theorem capacity_penalize_antitone (a x : L) (v : ℝ) :
    Antitone (fun c => (D.penalize a c).capacity x v) := by
  intro c c' h
  apply capacity_mono_degree
  intro y _
  rw [penalize_apply, penalize_apply]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right h (gap_nonneg ..))))

/-- Error in approximating capacity by penalized profit, uniform over the
additional cut `x`. -/
theorem capacity_penalize_sub_le (a : L) (c : ℝ≥0) (x : L) (v : ℝ) :
    (D.penalize a c).capacity x v - D.capacity (x ⊓ a) v ≤
      (D.penalize a c).capacity ⊤ v - D.capacity a v := by
  let E := D.penalize a c
  have h := E.capacity_supermod v x a
  dsimp only [E] at h
  rw [D.capacity_penalize_of_le le_rfl, D.capacity_penalize_of_le inf_le_right] at h
  linarith only [h, (D.penalize a c).capacity_mono (le_top (a := x ⊔ a)) v]

theorem capacity_le_of_reward {a : L} {v C : ℝ}
    (h : ∀ x ≤ a, ∀ d : ℝ, ↑d ≤ D.reward v x → d ≤ C) :
    D.capacity a v ≤ C := by
  refine D.capacity_le_of_forall fun x hx d hd => h x hx _ ?_
  rw [EReal.coe_add]
  exact add_le_add hd le_rfl

theorem penalize_bonus (a : L) (c : ℝ≥0) (v : ℝ) (x : L) :
    (D.penalize a c).reward (v+c) x = D.reward v x + ↑(c * rk (x ⊓ a)) := by
  rw [penalize_reward, D.reward_shift _ v, add_assoc, ← EReal.coe_add, gap]
  congr 2
  ring

/-- Bounds for reading the rank intersection of an optimizer with a probe cut
from the response to a bonus. The difference between the bounds is exactly the
error in the one-sided tangent approximation to capacity. -/
theorem capacity_probe (a : L) (v : ℝ) {x : L} (hx : x ≤ a)
    (h : D.reward v x = ↑(D.capacity a v))
    (b : L) (c : ℝ≥0) :
    D.capacity a v + c * rk (x ⊓ b) ≤ (D.penalize b c).capacity a (v+c) ∧
    (D.penalize b c).capacity a (v+c) ≤ D.capacity a (v+c) - c * gap x b := by
  let E := D.penalize b c
  let k := D.capacity a v + c * rk (x ⊓ b)
  have hx' : E.reward (v+c) x = ↑k := by
    unfold E k
    rw [penalize_bonus, h, EReal.coe_add]
  refine ⟨show k ≤ _ from EReal.coe_le_coe_iff.mp
    (hx'.ge.trans (E.reward_le_capacity _ hx)),
    E.capacity_le_of_reward fun y hy d hd => ?_⟩
  have hlo : E.reward (v+c) (y ⊓ x) ≤ ↑k := by
    unfold E k
    rw [penalize_bonus, EReal.coe_add]
    exact add_le_add (D.reward_le_capacity _ (inf_le_right.trans hx))
      (EReal.coe_le_coe_iff.mpr
        (mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf_right _ inf_le_right)) c.2))
  have hhi : E.reward (v+c) (y ⊔ x) ≤ ↑(D.capacity a (v+c) - c * gap x b) := by
    unfold E
    rw [penalize_reward, sub_eq_add_neg, EReal.coe_add]
    exact add_le_add (D.reward_le_capacity _ (sup_le hy hx))
      (EReal.coe_le_coe_iff.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (gap_mono_left le_sup_right _) c.2)))
  have hj := (add_le_add hd hx'.ge).trans
    ((E.reward_supermod (v+c) y x).trans (add_le_add hhi hlo))
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hj
  exact le_of_add_le_add_right hj

end OAI.NumberTheory.Langlands.Degree
