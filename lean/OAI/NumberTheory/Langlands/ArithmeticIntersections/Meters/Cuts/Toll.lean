module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cuts.ReelCurve

/-!
# A small surcharge
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Measurements

namespace Cuts
variable {p : ℕ} [Fact p.Prime] {N X : Type} [Finite X] (c : LocalScene p N)

structure Toll (x y : State c.D.data X) (d : ℝ) : Prop where
  balanced : x.val.price = y.val.price
  shift {H : ℝ} (h : 0 < H) :
    (both c H x y).val.price ≤
      (both c H x x).val.price + ((d/H : ℝ) : EReal)

variable {c}

lemma Toll.pull {Y : Type} [Finite Y] {x y} {d} (h : Toll c x y d) (e : Y ≃ X) :
    Toll c (x.pull e) (y.pull e) d where
  balanced := by rw [price_pull, price_pull, h.balanced]
  shift hH := by rw [← both_pull, ← both_pull, price_pull, price_pull]; exact h.shift hH

variable {I : Type} {Z : I → Type} [∀ i, Finite (Z i)]
variable [Fintype I] {x y : ∀ i, State c.D.data (Z i)} {d : I → ℝ}

lemma Toll.pack (h : ∀ i, Toll c (x i) (y i) (d i)) :
    Toll c (crowd x) (crowd y) (∑ i, d i) where
  balanced := by
    rw [crowd, crowd, State.price_pi, State.price_pi]
    exact Finset.sum_congr rfl fun i _ => (h i).balanced
  shift {H} hH := by
    rw [both_crowd, both_crowd, crowd, crowd, State.price_pi, State.price_pi, Finset.sum_div]
    let f : ℝ →+ EReal := ⟨⟨_, EReal.coe_zero⟩, EReal.coe_add⟩
    rw [show ((∑ i, d i / H : ℝ) : EReal) = _ from map_sum f _ _, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).shift hH

end Cuts
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
