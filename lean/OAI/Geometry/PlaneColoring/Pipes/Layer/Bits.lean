module
public import OAI.Geometry.PlaneColoring.Pipes.Layer

/-! Reading pegs in a packed layer. -/

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Pipes.Layer
open Fan

def monoVal {α} (pal mark l r near : α) (k : C) : α :=
  if k = 0 then pal else if k = 1 then mark else if k = 2 then l else if k = 3 then r else near

private theorem low {m n} {a : BitVec m} {b : BitVec n} {i : Nat} (h : i < n) :
    (a ++ b).getLsbD i = b.getLsbD i := by rw [BitVec.getLsbD_append, ite_eq_left h]

private theorem high {m n} {a : BitVec m} {b : BitVec n} {i : Nat} (h : n ≤ i) :
    (a ++ b).getLsbD i = a.getLsbD (i-n) := by rw [BitVec.getLsbD_append, ite_eq_right (Nat.not_lt.mpr h)]

variable (s p : BitVec 64) (a b l r n : Mask) (h : BitVec 2) (z : Bool)

theorem bit_on :
    (pack s p a b l r n h z).bit on = z := by
  unfold bit pack
  repeat rw [high]; rotate_left; decide
  cases z <;> rfl

theorem bit_hot (t : Bool) :
    (pack s p a b l r n h z).bit (hot t) = h.getLsbD (if t then 1 else 0) := by
  unfold bit pack
  cases t
  all_goals
    repeat rw [high]; rotate_left; decide
    rw [low]
    · rfl
    · decide

theorem bit_next (i j : C) :
    (pack s p a b l r n h z).bit (next i j) = s.getLsbD (i ++ j).toNat := by
  have e : (next i j).toNat = (i ++ j).toNat := by revert i j; decide
  rw [pack, bit, e]
  apply low; exact BitVec.isLt _

theorem bit_recv (i : Mask) :
    (pack s p a b l r n h z).bit (recv i) = p.getLsbD i.toNat := by
  have e : (recv i).toNat = i.toNat + 64 := by revert i; decide
  rw [pack, bit, e, high (Nat.le_add_left ..), Nat.add_sub_cancel]
  apply low; exact BitVec.isLt _

private theorem stop {m} (i : C) {a : BitVec m} {b : Mask} :
    (a ++ b.setWidth 8).getLsbD i.toNat = b.getLsbD i.toNat := by
  have h : i.toNat < 8 := i.isLt
  rw [low h, BitVec.getLsbD_setWidth, decide_eq_true h, Bool.true_and]

private theorem peel {m} {a : BitVec m} {b : BitVec 8} {i : Nat} {v}
    (e : a.getLsbD i = v) :
    (a ++ b).getLsbD (i+8) = v := by
  rw [high (Nat.le_add_left ..), Nat.add_sub_cancel, e]

theorem bit_mono (k : C) (hk : k < 5) (i : C) :
    (pack s p a b l r n h z).bit (mono k i) =
      (monoVal a b l r n k).getLsbD i.toNat := by
  have e : (mono k i).toNat = i.toNat + 8*k.toNat + 64 + 64 := by
    clear hk; revert k i; decide
  rw [pack, bit, e, high (Nat.le_add_left ..), Nat.add_sub_cancel,
    high (Nat.le_add_left ..), Nat.add_sub_cancel]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by clear e; revert k; decide
  rcases hk' with rfl | rfl|rfl | rfl|rfl
  · exact stop i
  · exact peel (stop i)
  · exact peel (peel (stop i))
  · exact peel (peel (peel (stop i)))
  · exact peel (peel (peel (peel (stop i))))

end OAI.Geometry.PlaneColoring.Pipes.Layer
