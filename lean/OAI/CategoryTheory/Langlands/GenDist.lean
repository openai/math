module

public import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# PP operations commute with generic reduction up to sublinear error
-/

public section
namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open Filter Topology
open scoped Ac

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {A B : FB C} (f : Mor A B) (S T : Sb (gen C A))

lemma sublinear_push_genRed :
    Tendsto (fun d => dist (genRed d (((gen C).map f).push S))
      (((win d).map f).push (genRed d S)) / d) atTop (𝓝 0) := by
  convert (tendsto_gap_genRed (((gen C).map f).push S) ⊥).sub (tendsto_gap_push_genRed f S ⊥) using 1
  · ext d
    rw [dist_eq_rdist, rdist_comm, rdist_of_le (push_genRed_le d S f), genRed_bot,
      gap, gap, inf_bot_eq, inf_bot_eq, ← sub_div, sub_sub_sub_cancel_right]
  · rw [sub_self]

lemma sublinear_pull_genRed (T : Sb (gen C B)) :
    Tendsto (fun d => dist (genRed d (((gen C).map f).pull T))
      (((win d).map f).pull (genRed d T)) / d) atTop (𝓝 0) := by
  convert (tendsto_gap_genRed ⊤ (((gen C).map f).pull T)).sub (tendsto_gap_push_genRed f ⊤ T) using 1
  · ext d
    rw [dist_eq_rdist, rdist_of_le (genRed_le_pull d T f), genRed_top, Mor.gap_gc,
      gap, gap, top_inf_eq, top_inf_eq, ← sub_div]
    ring
  · rw [Mor.gap_gc, sub_self]

lemma sublinear_sup_genRed :
    Tendsto (fun d => dist (genRed d (S ⊔ T)) (genRed d S ⊔ genRed d T) / d) atTop (𝓝 0) := by
  convert (tendsto_gap_genRed (S ⊔ T) T).sub (tendsto_gap_genRed S T) using 1
  · ext d
    have hT : genRed d T ≤ genRed d (S ⊔ T) := genRed_mono d le_sup_right
    rw [dist_eq_rdist, rdist_comm, rdist_of_le (sup_le (genRed_mono d le_sup_left) hT),
      gap_eq, gap_eq, sup_eq_left.mpr hT, ← sub_div, sub_sub_sub_cancel_right]
  · rw [gap_eq, gap_eq, sup_eq_left.mpr le_sup_right, sub_self]

lemma sublinear_inf_genRed :
    Tendsto (fun d => dist (genRed d (S ⊓ T)) (genRed d S ⊓ genRed d T) / d) atTop (𝓝 0) := by
  convert (tendsto_gap_genRed S (S ⊓ T)).sub (tendsto_gap_genRed S T) using 1
  · ext d
    have hS : genRed d (S ⊓ T) ≤ genRed d S := genRed_mono d inf_le_left
    rw [dist_eq_rdist, rdist_of_le (le_inf hS (genRed_mono d inf_le_right)),
      gap, gap, inf_eq_right.mpr hS, ← sub_div]
    ring
  · rw [gap, gap, inf_eq_right.mpr inf_le_left, sub_self]

end OAI.CategoryTheory.Langlands
