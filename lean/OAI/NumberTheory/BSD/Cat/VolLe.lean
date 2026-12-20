module
public import OAI.NumberTheory.BSD.Cat.Exact

public section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

variable {C : Stage} {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

theorem vol_le_of_injective (h : Function.Injective f) : X.vol ≤ Y.vol :=
  (len_map_of_injective h ⊤).ge.trans (Cut.len_le_vol _)

private theorem sum_eq (f : X ⟶ₒ Y) :
    len f.ker + len f.range = X.vol := by
  rw [add_comm]
  simpa using f.rank ⊤

private theorem range_le (f : X ⟶ₒ Y) : len f.range ≤ X.vol :=
  (le_add_of_nonneg_left f.ker.len_nonneg).trans (sum_eq f).le

theorem vol_le_of_surjective (h : Function.Surjective f) : Y.vol ≤ X.vol := by
  simpa [range_eq_top.mpr h] using range_le f

theorem Exact.vol_le (h : f.Exact g) : Y.vol ≤ X.vol + Z.vol := by
  rw [← sum_eq g, ← h.range]
  exact add_le_add (range_le f) g.range.len_le_vol

theorem LExact.vol_le (h : f.LExact g) : Y.vol ≤ X.vol + Z.vol := h.exact.vol_le
theorem RExact.vol_le (h : f.RExact g) : Y.vol ≤ X.vol + Z.vol := h.exact.vol_le

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
