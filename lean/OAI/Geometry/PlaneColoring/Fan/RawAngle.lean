module
public import OAI.Geometry.PlaneColoring.PolarInnerProduct
public import OAI.Geometry.PlaneColoring.Fan.Bits

/-! Angular congruences at direction indices. -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan.RawAngle

variable (α : J → ℝ)

def angle (d : D) : AddCircle (6 : ℝ) := ↑(α d.j + d.k.toNat : ℝ)

private lemma roll {d e : D} (n : ℕ)
    (h : e.j = d.j ∧
      (e.k.toNat = d.k.toNat + n ∨ e.k.toNat + 6 = d.k.toNat + n)) :
    angle α e = angle α d + ↑(n : ℝ) := by
  unfold angle
  rw [h.1, ← AddCircle.coe_add, add_assoc, ← Nat.cast_add]
  rcases h.2 with h | h
  · rw [h]
  · rw [← h, Nat.cast_add, ← add_assoc, Nat.cast_ofNat]
    symm
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

lemma opp {d : D} (hd : d < 48) :
    angle α d.opp = angle α d + ↑(3 : ℝ) :=
  roll α 3 (by revert d; decide)

lemma rot {d : D} (hd : d < 48) :
    angle α d.rot = angle α d + ↑(1 : ℝ) := by
  simpa only [Nat.cast_one] using
    roll α (d := d) (e := d.rot) 1 (by revert d; decide)

lemma rotBack {d : D} (hd : d < 48) :
    angle α d.rotBack = angle α d - ↑(1 : ℝ) := by
  apply eq_sub_of_add_eq
  symm
  simpa only [Nat.cast_one] using
    roll α (d := d.rotBack) (e := d) 1 (by revert d; decide)

end OAI.Geometry.PlaneColoring.Fan.RawAngle

namespace OAI.Geometry.PlaneColoring.Fan

@[simp] lemma D.j_opp (d : D) : d.opp.j = d.j := by revert d; decide
@[simp] lemma D.j_rot (d : D) : d.rot.j = d.j := by revert d; decide
@[simp] lemma D.j_rotBack (d : D) : d.rotBack.j = d.j := by revert d; decide

end OAI.Geometry.PlaneColoring.Fan
