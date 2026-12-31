module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Frame

/-!
# Word masks for label budgets

`tang` and `oneU` permit respectively zero or at most one label
(index 0). Including rules for taking one derivative.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

theorem tang.word_count (w : List (Fin 4)) : w ∈ tang ↔ w.count 0 = 0 :=
  List.count_eq_zero.symm

theorem tang.afterNe {i} (hi : i ≠ 0) (w : List (Fin 4)) (hw : w ∈ tang) :
    w ++ [i] ∈ tang := by
  simpa [tang.word_count, hi] using hw

namespace Frame.oneU

theorem word_count (w : List (Fin 4)) : w ∈ oneU ↔ w.count 0 ≤ 1 := by
  have e : (fun i : Fin 4 => (if i = 0 then some () else none).isSome) = (· == 0) := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  change (w.filterMap _).length ≤ 1 ↔ _
  rw [List.length_filterMap_eq_countP, e]
  rfl

theorem ofTang : tang ≤ oneU := by
  intro w hw
  rw [word_count, (tang.word_count w).mp hw]; decide

theorem afterZero (w : List (Fin 4)) : w ++ [0] ∈ oneU ↔ w ∈ tang := by
  simp [word_count, tang.word_count]

theorem afterNe {i} (hi : i ≠ 0) (w : List (Fin 4)) (hw : w ∈ oneU) :
    w ++ [i] ∈ oneU := by
  simpa [word_count, hi] using hw

theorem afterTang (i) (w : List (Fin 4)) (hw : w ∈ tang) : w ++ [i] ∈ oneU := by
  by_cases hi : i = 0
  · exact hi ▸ (afterZero _).mpr hw
  · exact afterNe hi w (ofTang hw)

end Frame.oneU

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
