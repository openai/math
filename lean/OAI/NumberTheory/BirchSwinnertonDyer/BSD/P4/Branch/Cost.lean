module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BranchCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Cash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Fee

/-!
# The fee at a removal branch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

namespace Branch

section
variable (b : Branch) (X Y : Ribbon)

/-- Gap at the input width. -/
def gap : ℝ := b.edge.mass - X.width b.leaf

/-- The pin duration to *recover* the output. -/
def pin : ℝ := |Y.width b.leaf|

theorem pin_nonneg : 0 ≤ b.pin Y := abs_nonneg _

/-- Padding seam (leaf to hook). -/
def pad : Seam := b.edge.pad (b.gap X)

/-- Hook bill: guards the leaf pin contact through the pad. -/
def lock : ℝ := b.edge.lock (b.gap X) b.place (b.pin Y)

theorem lock_nonneg : 0 ≤ b.lock X Y := b.edge.lock_nonneg _ _ (b.pin_nonneg _)

/-- Root bill: if the hook is not the center, transfer through its spoke. -/
def cost : ℝ :=
  if b.hook = Y.star.root then b.lock X Y
    else (Y.star.spoke b.hook).price b.place (b.lock X Y)

theorem cost_nonneg : 0 ≤ b.cost X Y := by
  unfold cost; split
  · exact b.lock_nonneg ..
  · exact Spoke.price_nonneg _ _ (b.lock_nonneg ..)

/-- Root fee for the entire removal map. -/
def fee : Wide.Fee (Place ℚ) :=
  Wide.Fee.shift (Finsupp.single b.place (b.cost X Y))

theorem one_le_fee : 1 ≤ b.fee X Y := by
  rw [fee, ← Wide.Fee.shift_zero, Wide.Fee.shift_le_shift]
  exact Finsupp.single_nonneg.mpr (b.cost_nonneg ..)

theorem fee_of_ne {v : Place ℚ} (hv : v ≠ b.place) : b.fee X Y v = 1 := by
  simp [fee, hv]
end


variable {b c : Branch} {X Y Z W : Ribbon} {d : Pole} {s : Set ℝ}

theorem Fits.gap_pos (h : b.Fits X Y) : 0 < b.gap X := sub_pos.mpr h.width

theorem Fits.pin (h : b.Fits X Y) (hy : Y.Good d s) : b.pin Y = Y.width b.leaf :=
  abs_of_nonneg (h.leaf_nonneg hy)

namespace MatchLeaf

variable (h : b.MatchLeaf X Y Z W)
include h

theorem gap : b.gap X = b.gap Z := by simp [Branch.gap,Ribbon.width,h.x]

theorem pad : b.pad X = b.pad Z := by rw [Branch.pad,h.gap]; rfl

theorem pin : b.pin Y = b.pin W := by simp [Branch.pin,Ribbon.width,h.y]

theorem lock : b.lock X Y = b.lock Z W := by rw [Branch.lock,h.gap,h.pin]; rfl

theorem cost (r : Y.star.root = W.star.root)
    (e : b.hook ≠ W.star.root → Y.star.spoke b.hook = W.star.spoke b.hook) :
    b.cost X Y = b.cost Z W := by
  simp +contextual [Branch.cost,r,e,h.lock]

theorem fee (r : Y.star.root = W.star.root)
    (e : b.hook ≠ W.star.root → Y.star.spoke b.hook = W.star.spoke b.hook) :
    b.fee X Y = b.fee Z W := by rw [Branch.fee,h.cost r e]; rfl

end MatchLeaf

theorem Square.cost (h : Square b c X Y Z W) : b.cost X Y = b.cost Z W :=
  h.matchLeaf.cost h.yw.root h.spoke

theorem Square.fee (h : Square b c X Y Z W) : b.fee X Y = b.fee Z W :=
  h.matchLeaf.fee h.yw.root h.spoke


/-- Covariance of the removal cost under homogeneous scaling.
Only need compare the input/output removed leaf and the hook spoke (if any). -/
structure Zoom (a : ℝ) (b c : Branch) (X Y Z W : Ribbon) : Prop where
  place : c.place = b.place
  edge : Spoke.Zoom a b.edge c.edge
  x : Z.width c.leaf = a * X.width b.leaf
  y : W.width c.leaf = a * Y.width b.leaf
  root : c.hook = W.star.root ↔ b.hook = Y.star.root
  spoke : b.hook ≠ Y.star.root →
    Spoke.Zoom a (Y.star.spoke b.hook) (W.star.spoke c.hook)

namespace Zoom
variable {a : ℝ} (h : Zoom a b c X Y Z W)
include h

theorem gap : c.gap Z = a * b.gap X := by
  simp [Branch.gap,h.edge.mass,h.x,mul_sub]

theorem pin : c.pin W = a * b.pin Y := by
  simp [Branch.pin,h.y,abs_of_pos h.edge.pos]

theorem lock : c.lock Z W = a * b.lock X Y := by
  simp [Branch.lock,h.gap,h.place,h.pin,h.edge.lock]

theorem cost : c.cost Z W = a * b.cost X Y := by
  by_cases r : b.hook = Y.star.root
  · simp only [Branch.cost,h.root,r,↓reduceIte,h.lock]
  · simp only [Branch.cost,h.root,r,↓reduceIte,h.lock,h.place,(h.spoke r).price]

end Zoom

end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
