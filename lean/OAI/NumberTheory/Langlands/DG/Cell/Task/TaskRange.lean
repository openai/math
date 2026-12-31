module

public import OAI.NumberTheory.Langlands.DG.Cell.Task.TaskSolve
public import OAI.NumberTheory.Langlands.DG.Cell.Arrow
public import OAI.NumberTheory.Langlands.DG.Shape.NegArrow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


namespace Task

variable {C : DGCat} {D : DGCat} {x : K.Obj → C.Obj} {w z : K.Obj → D.Obj}

theorem exists_range (T : Task x w z) {p} (r : Horizon K p) (hp : p 0)
    (good : ∀ i j n, p n → Function.Bijective ((T.test i j).homology n)) :
    ∃ b l, T.Solution b l := by
  apply T.exists_solution
  intro b l h i j t a H
  by_cases e : a = 0
  · rw [e,map_zero,map_zero]
    exact solvable_zero
  by_cases room : p (1+(1+t))
  · exact (h.obstruction H).solve ((T.test i j).fill_of _
      (good i j _ room).1 (good i j _ (r.down (by omega) room)).2)
  obtain all | neg := r.size
  · exact (room (all _)).elim
  have := neg H.deg H.eps e
  have z : ¬(1+(1+t) ≤ 0) := fun hz => room (r.down hz hp)
  obtain rfl : t = -1 := by omega
  exact (h.obstruction H).solve_of (good i j 0 hp).2 (h.deg.val H.deg)
    (arrow_curve (neg.arrow H.deg) h.deg h.reduced).symm

end Task

end Cell
end OAI.NumberTheory.Langlands.DG
