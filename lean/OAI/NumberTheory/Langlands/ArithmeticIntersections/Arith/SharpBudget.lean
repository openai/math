module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Sharpness via budgets
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
variable {R : Arith}

theorem Bundle.integral_iff_range (A B C : R.Bundle)
    (f : Mor A.gen B.gen) (i : Mor B.obj C.obj) (j : Mor A.obj C.obj)
    (h : (B.map C i).Monic) (sq : f ≫ₐ B.map C i = A.map C j) :
    A.Integral B f ↔ j.range ≤ i.range := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [map_seq_map, map_inj] at sq
    rw [←sq]
    exact Mor.range_seq_le ..
  · intro k
    obtain ⟨g,e⟩ := ((B.monic_map_iff C i).mp h).exists_lift j k
    exact ⟨g,h.cancel.mp (by rw [map_seq_map,e,sq])⟩

namespace Place
variable (v : R.Place) (A B : R.Bundle) (f : Mor A.obj B.obj) {d : ℝ}

theorem vanishesTo_iff_budget (hd : 0 ≤ d) :
    v.VanishesTo f d ↔ A.Budget B (A.map B f) (v.twist (-d)) := by
  rw [v.vanishesTo_iff_range f hd]
  have eq := v.map_lower (neg_nonpos.mpr hd) B
  exact (A.integral_iff_range (B.shift v (-d)) B _ _ f (by rw [eq]; exact (IsoA.refl _).hom_monic)
    (by rw [eq,Mor.seq_aid])).symm

theorem capturesLoss_iff_budget (hf : (A.map B f).IsIso) (hd : 0 ≤ d) :
    v.CapturesLoss f d ↔ B.Budget A hf.iso.inv (v.twist d) := by
  have η : (R.η.map f).IsIso := by
    have r := (A.iso.hom_isIso.seq hf).seq B.iso.inv_isIso
    simpa only [Bundle.iso_seq_map,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid] using r
  rw [v.capturesLoss_iff_range η hd,
    ←(B.shift v (-d)).integral_iff_range A B hf.iso.inv f _ hf.monic
      (by rw [v.map_lower (neg_nonpos.mpr hd) B]; exact hf.iso.inv_hom)]
  change (B.twist (v.twist (-d))).Integral _ _ ↔ _
  rw [←Bundle.budget_zero, Bundle.budget_twist_left,twist_neg,sub_neg_eq_add,zero_add]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
