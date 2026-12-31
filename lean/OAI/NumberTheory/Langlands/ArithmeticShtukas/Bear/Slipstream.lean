module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Marks
import OAI.NumberTheory.Langlands.Cube.Round
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Run
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal

/-! Meal complex of a flight. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Cube Filter Cuisine Supply
open scoped Ac Topology

variable {I : Type} {M : Machine I} [Serre.Available.{0}] {n : ℕ}
variable {s : Station I} {φ : Flight M n} {y : Qty}

theorem streamlined (v : Viewer M) (a) (h : φ.Valid s y)
    (ok : ∀ t, (plank s.U v.lamp).ok (glow v.lamp ((φ.box v a).obj t))) :
    Holistic s.U v.lamp (φ.box v a) := by
  intro k
  apply Round.diff_sq
  intro u w
  by_cases g : ∃ t : Layer n (k+1), Edge u.val t.val ∧ Edge t.val w.val
  · obtain ⟨t,r,e⟩ := g
    use mealMap s.U v.lamp (((φ.box v a).edge _ _ r).seq ((φ.box v a).edge _ _ e))
    intro z i j
    rw [← mealMap_seq _ _ (ok z)]
    exact mealMap_congr _ (h.sound.mono <| fun _ m => φ.box_diamond v m a _ _ _ _ i j r e)
  · exact ⟨0, fun t r e => (g ⟨t,r,e⟩).elim⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
