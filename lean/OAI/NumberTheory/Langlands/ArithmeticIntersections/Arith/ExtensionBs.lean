module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ExtensionRowFun
public import OAI.NumberTheory.Langlands.BsRows

/-!
# Strong maps on bounded-slopes rows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith} {m : Map R S}

private theorem tiltSup_le (A : R.Bundle) (x y : ℝ) :
    A.tiltSup [] x ≤ y ↔ ∀ U : A.Cut, A.d U ≤ ↑(y + x * R.rank U.obj : ℝ) := by
  rw [Bundle.tiltSup, iSup_le_iff]
  simp only [List.map_nil, List.sum_nil, EReal.coe_zero, add_zero, EReal.coe_add]
  exact forall_congr' fun U => EReal.sub_le_iff_le_add (by simp) (by simp)

theorem Bundle.slopesIn_iff_tiltSup (A : R.Bundle) (a b : ℝ) :
    A.SlopesIn a b ↔ (A.tiltSup [] a ≤ ↑(A.deg - a * A.rank : ℝ)) ∧ A.tiltSup [] b ≤ 0 := by
  rw [← EReal.coe_zero, tiltSup_le, tiltSup_le]
  have e (x y z : ℝ) : x - y + z = x - (y - z) := by ring
  simp only [zero_add, e, ← mul_sub]
  exact ⟨fun h => ⟨h.lower, h.upper⟩, fun h => ⟨h.1, h.2⟩⟩

namespace Map.Strong

variable (hm : m.Strong)
include hm

theorem slopesIn_iff (A : R.Bundle) (a b : ℝ) :
    (m.bundle A).SlopesIn a b ↔ A.SlopesIn a b := by
  have k (x : ℝ) : (m.bundle A).tiltSup [] x = A.tiltSup [] x := hm A [] x
  have d : (m.bundle A).deg = A.deg := m.deg_eq _
  have r : (m.bundle A).rank = A.rank := m.rank_eq _
  rw [Bundle.slopesIn_iff_tiltSup, Bundle.slopesIn_iff_tiltSup, k, k, d, r]

theorem boundedSlopes_iff (A : R.Bundle) :
    (m.bundle A).BoundedSlopes ↔ A.BoundedSlopes :=
  exists_congr fun _ => exists_congr fun _ => hm.slopesIn_iff ..

variable [BsClosed R] [BsClosed S]

@[instance_reducible]
def bsR (hm : m.Strong) : RowFun R.Bs S.Bs :=
  S.bs.liftR (R.bs.inclR.seq m.bundleR) fun X =>
    (hm.boundedSlopes_iff X.val).mpr X.property

theorem bsR_row (A : Row R.Bs) :
    (hm.bsR.row A).asB = m.bundleR.row A.asB := rfl

end Map.Strong
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
