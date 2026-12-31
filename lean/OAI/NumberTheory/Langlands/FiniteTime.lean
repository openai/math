module

public import OAI.NumberTheory.Langlands.WeilDegree.Degree
public import OAI.NumberTheory.Langlands.TimeDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Time as degree times log q
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]

private theorem compact_fiber (n : ℤ) : IsCompact {g : W | deg g = n} := by
  obtain ⟨f, hf⟩ := deg_surjective (W := W) n
  convert compact_ker.image (continuous_const.mul continuous_id : Continuous fun g => f * g) using 1
  ext g
  constructor
  · intro (h : deg g = n)
    exact ⟨f⁻¹ * g, by simp [hf, h], mul_inv_cancel_left f g⟩
  · rintro ⟨x, (hx : deg x = 0), rfl⟩
    simp [hf, hx]

private theorem logq_pos : 0 < Real.log (q W) :=
  Real.log_pos (by exact_mod_cast one_lt_q)


instance (priority := low) : HasTime W where
  time x := deg x * Real.log (q W)
  time_mul := by simp [add_mul]
  continuous_time := (continuous_of_discreteTopology (f := fun n : ℤ =>
    (n : ℝ) * Real.log (q W))).comp continuous_deg
  exists_pos := ⟨frob W, by simpa using (logq_pos (W := W))⟩
  compact_time a b := by
    convert (Set.finite_Icc ⌈a / Real.log (q W)⌉ ⌊b / Real.log (q W)⌋).isCompact_biUnion
      (fun n _ => compact_fiber (W := W) n) using 1
    ext g
    simp [Int.ceil_le, Int.le_floor, div_le_iff₀ logq_pos, le_div_iff₀ logq_pos]

theorem WeilDegree.time_eq (x : W) :
    HasTime.time x = deg x * Real.log (q W) := rfl

end OAI.NumberTheory.Langlands
