module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Bid

/-!
# Repeatable bids
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {D : Stage p N (.fixed L)}
variable {w : World D} {b : ℝ} {P : World D → Prop}

structure Ladder (w : World D) (b : ℝ) (P : World D → Prop) : Prop where
  extend {v u} : w ≤ v → v ≤ u → P v → P u
  run {v} : w ≤ v → v.Bid b (fun u _ => P u)

lemma Ladder.bid (h : w.Ladder b P) : w.Bid b (fun v _ => P v) := h.run le_rfl

lemma ladder_sum {ι : Type*} [Fintype ι] {R : ι → World D → Prop} {f : ι → ℝ}
    (h : ∀ i, w.Ladder (f i) (R i)) :
    w.Ladder (∑ i, f i) (fun v => ∀ i, R i v) where
  extend hv hu k i := (h i).extend hv hu (k i)
  run hv := Bid.family (fun i _ _ ht => (h i).extend (hv.trans ht))
    (fun i _ ht => (h i).run (hv.trans ht))

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
