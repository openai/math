module

public import OAI.CategoryTheory.Langlands.Skew.LimitAPI.LimitAPI
import OAI.CategoryTheory.Langlands.Skew.Batch.Form
import OAI.CategoryTheory.Langlands.Skew.Batch.Limit.Shift

/-!
# Closure of the packet limit ABI
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands.Depths _root_.MeasureTheory Filter
open scoped NumberTheory.Langlands.Ac Topology

theorem LimitAPI.proved : LimitAPI where
  exists_limit := by
    intro _ _ _ _ _ B U
    exact ⟨B.limit U⟩
  shift := by
    intro _ _ _ _ _ _ _ L s
    exact ⟨L.shift s, L.shift_F_rep s⟩

end OAI.CategoryTheory.Langlands.Skew
