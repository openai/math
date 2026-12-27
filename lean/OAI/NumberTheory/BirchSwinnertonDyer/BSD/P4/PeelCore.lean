module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellDress
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Live
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.KnotVector

/-!
# Spectator peel: geometry

`Peel X Y Z` says three dressed cells are valid, with second scalar,
first and second in disjoint blocks, and third obtained by attaching the
second as spectator to the first. Such data determines a tensor
product isomorphism (`Dress.peel`, see `Peel`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log P2
variable {C : Context}

namespace TCell
variable (r : Pole) (x y z : TCell)

/-- Attach as scalar spectator (word on y ignored). -/
@[instance_reducible] def attach : TCell where
  w := x.w
  ps := x.ps + y.ps
  d := x.d.boxplus r y.d

/-- Empty scalar spectator. -/
@[instance_reducible] def nominal : TCell := ⟨1,0,LegTwist.base r⟩

@[simp] theorem attach_w : (x.attach r y).w = x.w := rfl
@[simp] theorem attach_ps : (x.attach r y).ps = x.ps + y.ps := rfl
@[simp] theorem attach_d : (x.attach r y).d = x.d.boxplus r y.d := rfl
@[simp] theorem nominal_w : (nominal r).w = 1 := rfl
@[simp] theorem nominal_ps : (nominal r).ps = 0 := rfl
@[simp] theorem nominal_d : (nominal r).d = LegTwist.base r := rfl

theorem attach_assoc : (x.attach r y).attach r z = x.attach r (y.attach r z) :=
  TCell.ext rfl (add_assoc ..) (LegTwist.boxplus_assoc ..)

@[simp] theorem attach_nominal : x.attach r (nominal r) = x :=
  TCell.ext rfl (add_zero _) (LegTwist.boxplus_base ..)

variable {x y}

theorem attach_comm (h : x.w = y.w) : x.attach r y = y.attach r x :=
  TCell.ext h (add_comm ..) (LegTwist.boxplus_comm ..)

theorem nominal_attach (h : x.w = 1) : (nominal r).attach r x = x := by
  rw [attach_comm _ h.symm, attach_nominal]

variable {r} {s t : Set ℝ}

theorem Fits.attach (h : x.Fits r s) (k : y.Fits r t) : (x.attach r y).Fits r (s ∪ t) where
  w := h.w.trans Set.subset_union_left
  ps p hp := (Multiset.mem_add.mp hp).elim (fun hp => (h.ps p hp).trans Set.subset_union_left)
    (fun hp => (k.ps p hp).trans Set.subset_union_right)
  d := (LegTwist.live_boxplus_subset ..).trans (Set.union_subset_union h.d k.d)

theorem Fits.nominal : (nominal r).Fits r s := by constructor <;> simp

end TCell

variable {s t : Set ℝ}

theorem Context.Block.cross (hs : C.Block s) (ht : C.Block t) (d : Disjoint s t) :
    Cross (C.inBlock s) (C.inBlock t) (C.inBlock (s ∪ t)) :=
  ⟨C.inBlock_mono Set.subset_union_left, C.inBlock_mono Set.subset_union_right,
    C.R.palette.live.commute (C.model.spread_disjoint hs.subset ht.subset d)⟩

namespace Dress

/-- Valid cells related by spectator attachment in disjoint blocks. -/
structure Peel (X Y Z : Dress C) : Prop where
  x : X.Valid
  y : Y.Valid
  z : Z.Valid
  disjoint : Disjoint X.support Y.support
  scalar : Y.cell.w = 1
  cell : Z.cell = X.cell.attach C.R.ref Y.cell

variable {X Y Z : Dress C}

namespace Peel
variable (h : Peel X Y Z)
include h

theorem w : Z.cell.w = X.cell.w := by rw [h.cell]; rfl
theorem ps : Z.cell.ps = X.cell.ps + Y.cell.ps := by rw [h.cell]; rfl
theorem d : Z.cell.d = X.cell.d.boxplus C.R.ref Y.cell.d := by rw [h.cell]; rfl

theorem cross : Cross (C.inBlock X.support) (C.inBlock Y.support)
    (C.inBlock (X.support ∪ Y.support)) :=
  h.x.block.cross h.y.block h.disjoint

theorem swap (hx : X.cell.w = 1) : Peel Y X Z :=
  ⟨h.y,h.x,h.z,h.disjoint.symm,hx,h.cell.trans (TCell.attach_comm _ (hx.trans h.scalar.symm))⟩

end Peel
end Dress
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
