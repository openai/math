module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line

/-!
# Generic arrows on shifted bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place)

theorem map_trans {a b : ℝ} (h : a ≤ b) (A : R.Bundle) :
    (A.shift v a).map (A.shift v b) (v.trans a b A.obj) = aid _ := by
  change (A.shift v a).map (A.shift v b) (aid A.obj ⊗ₐ v.step a b) = _
  unfold Bundle.shift
  rw [Bundle.map_reframe, Bundle.map_tensor, Bundle.map_aid,
    v.map_step h]
  erw [tMap_aid, Mor.aid_seq, IsoA.inv_hom]
  rfl

theorem map_shift_map (a : ℝ) (A B : R.Bundle) (f : Mor A.obj B.obj) :
    (A.shift v a).map (B.shift v a) ((v.shift a).map f) = A.map B f := by
  change (A.shift v a).map (B.shift v a) (f ⊗ₐ aid _) = _
  unfold Bundle.shift
  rw [Bundle.map_reframe, Bundle.map_tensor, Bundle.map_aid]
  erw [tRUnit_nat, IsoA.inv_hom_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
