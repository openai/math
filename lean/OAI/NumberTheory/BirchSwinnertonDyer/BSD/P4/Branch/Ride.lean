module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BranchCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid

/-!
# Shapes for comparing removals

For removal compatibility with ribbon operations, keep the *branch*
(including its edge) fixed, but allow the star spokes to vary.
Require coverage for both the initial and the final diagram, and
identical base data at the removed leaf. No condition on the movement
of the star's center; in particular an attachment vertex initially at
the center can become a leaf.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch

open P3.Stars P2 Ribbon

/-- The removal operation along this branch is available. -/
structure Run (b : Branch) (C : Context) (X Y : Ribbon) : Prop extends b.Fits X Y where
  src : X.Valid C
  tgt : Y.Valid C

/-- Two removals to compare, along a common branch with the same leaf bases. -/
structure Ride (b : Branch) (C : Context) (X Y Z W : Ribbon) : Prop where
  first : b.Run C X Y
  last : b.Run C Z W
  align : b.MatchLeaf X Y Z W

variable {C : Context} {b : Branch} {X Y Z W : Ribbon}

lemma Applies.restrict (h : b.Applies X Y) : Restrict Y X :=
  ⟨h.toCover.le, h.root.symm, h.coeff.symm, h.base.ge⟩

lemma Applies.tag (h : b.Applies X Y) (x) : b.Applies (X.tag x) (Y.tag x) where
  toCover := h.toCover
  valid := h.valid
  width := h.width
  coeff := rfl
  base := h.base

lemma Fits.tag (h : b.Fits X Y) (x) : b.Fits (X.tag x) (Y.tag x) where
  toCover := h.toCover
  valid := h.valid
  width := h.width
  coeff := rfl
  base_away := h.base_away
  base_le := h.base_le

lemma Fits.run (h : b.Fits X Y) (hx : X.Valid C) (hy : Y.Valid C) : b.Run C X Y :=
  ⟨h,hx,hy⟩

lemma Applies.run (h : b.Applies X Y) (hx : X.Valid C) (hy : Y.Valid C) : b.Run C X Y :=
  ⟨h.fits,hx,hy⟩

lemma Run.tag (h : b.Run C X Y) (x) : b.Run C (X.tag x) (Y.tag x) :=
  ⟨h.toFits.tag x,h.src.tag x,h.tgt.tag x⟩

lemma Run.ride (h : b.Run C X Y) : b.Ride C X Y X Y :=
  ⟨h,h,rfl,rfl⟩

namespace Ride

variable (h : b.Ride C X Y Z W)
include h

lemma symm : b.Ride C Z W X Y :=
  ⟨h.last,h.first,h.align.x.symm,h.align.y.symm⟩

lemma trans {U V : Ribbon} (k : b.Ride C Z W U V) : b.Ride C X Y U V :=
  ⟨h.first,k.last,h.align.x.trans k.align.x,h.align.y.trans k.align.y⟩

lemma tag (x z) : b.Ride C (X.tag x) (Y.tag x) (Z.tag z) (W.tag z) :=
  ⟨h.first.tag _,h.last.tag _,h.align.x,h.align.y⟩

lemma root_iff : X.star.root = Z.star.root ↔ Y.star.root = W.star.root := by
  rw [h.first.root,h.last.root]

lemma base_iff : X.base ≤ Z.base ↔ Y.base ≤ W.base := by
  constructor
  · intro le i
    by_cases e : i = b.leaf
    · subst i; exact h.align.y.le
    rw [← h.first.base_away _ e, ← h.last.base_away _ e]
    exact le i
  · intro le i
    by_cases e : i = b.leaf
    · subst i; exact h.align.x.le
    rw [h.first.base_away _ e, h.last.base_away _ e]
    exact le i

section
variable (le : Y.star ≤ W.star)
include le

lemma spoke (ne : Y.star.root ≠ W.star.root) :
    Z.star.spoke X.star.root = W.star.spoke Y.star.root := by
  rw [h.first.root]
  exact h.last.spoke _ ⟨le.1 Y.star.root_mem,ne⟩

lemma connector : X.star.connector Z.star = Y.star.connector W.star := by
  by_cases e : Y.star.root = W.star.root
  · rw [Aster.connector_same (h.root_iff.mpr e), Aster.connector_same e]
  rw [Aster.connector_move (h.root_iff.not.mpr e), Aster.connector_move e]
  exact h.spoke le e

lemma canSwitch (a d : ℝ) :
    X.star.CanSwitch Z.star a d ↔ Y.star.CanSwitch W.star a d := by
  by_cases e : Y.star.root = W.star.root
  · exact ⟨fun p => Aster.canSwitch_same e (p.same (h.root_iff.mpr e)),
      fun p => Aster.canSwitch_same (h.root_iff.mpr e) (p.same e)⟩
  constructor
  · intro p
    apply Aster.canSwitch_move e
    rw [← h.spoke le e]; exact p.spoke (h.root_iff.not.mpr e)
  · intro p
    apply Aster.canSwitch_move (h.root_iff.not.mpr e)
    rw [h.spoke le e]; exact p.spoke e

lemma wordSwitch (x z) : X.star.Switch Z.star x z ↔ Y.star.Switch W.star x z := by
  by_cases e : Y.star.root = W.star.root
  · rw [Aster.switch_same (h.root_iff.mpr e), Aster.switch_same e]
  rw [Aster.switch_move (h.root_iff.not.mpr e), Aster.switch_move e,h.spoke le e]

lemma switch_iff (le' : X.star ≤ Z.star) : Switch X Z ↔ Switch Y W := by
  constructor
  · intro s
    refine ⟨le,h.base_iff.mp s.base,?_⟩
    rw [← h.first.coeff, ← h.last.coeff, ← h.wordSwitch le]
    exact s.coeff
  · intro s
    refine ⟨le',h.base_iff.mpr s.base,?_⟩
    rw [h.first.coeff,h.last.coeff,h.wordSwitch le]
    exact s.coeff

lemma charge : X.charge Z = Y.charge W := by
  unfold Ribbon.charge Aster.charge
  rw [h.first.coeff,h.connector le]

lemma switchFee : X.switchFee Z = Y.switchFee W := by
  unfold Ribbon.switchFee Aster.switchFee
  rw [h.first.coeff,h.connector le]

end
end Ride
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch
