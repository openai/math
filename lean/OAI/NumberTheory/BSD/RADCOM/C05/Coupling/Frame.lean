module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-! Closure conditions on domains of padded systems. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Padded

/-- Domain assignment closed monotonically. -/
structure Base (D : Finset ℕ → WallDom) : Prop where
  closed (s) : (D s).Closed
  zero {s} : (D s).Valid 0
  add {s A B} : (D s).Valid A → (D s).Valid B → (D s).Valid (A + B)
  mono {s t} : s ⊆ t → (D s).Subdom (D t)

/-- Compatible domains for a padded system. -/
structure Frame (D E : Finset ℕ → WallDom) (P : Finset ℕ → HMat ℕ → Prop) : Prop where
  base : Base D
  pad : Base E
  sub (s) : (E s).Subdom (D s)
  markClosed (s) : (D s).MarkClosed (P s)
  grade_mono {s t H} : s ⊆ t → P s H → P t H

variable {D E : Finset ℕ → WallDom} {P : Finset ℕ → HMat ℕ → Prop}
variable {s t : Finset ℕ} {A B : HMat ℕ} {p : Wall ℤ}

namespace Base

theorem add_union (h : Base D) (a : (D s).Valid A) (b : (D t).Valid B) :
    (D (s ∪ t)).Valid (A + B) :=
  h.add ((h.mono Finset.subset_union_left).valid a) ((h.mono Finset.subset_union_right).valid b)

theorem step (h : Base D) (a : (D s).Valid A) (b : (D s).Step p) :
    (D s).Valid (A + p.wt) :=
  (h.closed s).step a b

theorem pad (h : Base D) (z : Finset ℕ) : Base (fun s => D (z ∪ s)) where
  closed _ := h.closed _
  zero := h.zero
  add := h.add
  mono st := h.mono (Finset.union_subset_union (by rfl) st)

theorem axes (rw : Bool) : Base (WallDom.axes · rw) where
  closed _ := WallDom.axes_closed ..
  zero := by simp
  add := WallDom.Valid.add
  mono := WallDom.axes_mono rw

theorem kinds (k : Kinds) (rw : Bool) : Base (k.dom · rw) where
  closed _ := k.dom_closed ..
  zero := Kinds.Valid.zero
  add := Kinds.Valid.add
  mono := k.dom_mono rw

end Base

namespace Frame

theorem add_union (h : Frame D E P) (a : (D s).Valid A) (b : (E t).Valid B) :
    (D (s ∪ t)).Valid (A + B) :=
  h.base.add_union a ((h.sub t).valid b)

theorem step_left (h : Frame D E P) (b : (D s).Step p) :
    (D (s ∪ t)).Step p :=
  (h.base.mono Finset.subset_union_left).step b

theorem step_right (h : Frame D E P) (b : (E t).Step p) :
    (D (s ∪ t)).Step p :=
  (h.base.mono Finset.subset_union_right).step ((h.sub t).step b)

theorem mark (h : Frame D E P) (a : (D s).Valid A) (b : P s B) :
    (D s).Valid (A + B) :=
  (h.markClosed s).valid a b

theorem grade_left (h : Frame D E P) (a : P s A) : P (s ∪ t) A :=
  h.grade_mono Finset.subset_union_left a

theorem aux :
    Frame WallDom.rat WallDom.rat (fun s => (WallDom.rat s).Valid) where
  base := Base.axes false
  pad := Base.axes false
  sub _ := .refl _
  markClosed _ := ⟨(Base.axes false).zero, WallDom.Valid.add, WallDom.Valid.add⟩
  grade_mono st a := a.mono st

theorem extension (z : Finset ℕ) :
    Frame (fun s => WallDom.rat (z ∪ s)) WallDom.rat (fun _ => (WallDom.rat z).Valid) where
  base := aux.base.pad z
  pad := aux.pad
  sub _ := aux.base.mono Finset.subset_union_right
  markClosed _ := ⟨aux.base.zero, WallDom.Valid.add,
    fun a b => a.add (b.mono Finset.subset_union_left)⟩
  grade_mono _ a := a

theorem two (k : Kinds) (rw : Bool) : Frame (k.dom · rw) (k.dom · rw) k.Allows where
  base := Base.kinds k rw
  pad := Base.kinds k rw
  sub _ := .refl _
  markClosed s := k.markClosed s rw
  grade_mono st a := a.mono st

theorem coupled (k : Kinds) (z : Finset ℕ) :
    Frame (fun s => k.dom (z ∪ s) false) (k.dom · false) (fun s => k.Allows (z ∪ s)) where
  base := (Base.kinds k false).pad z
  pad := Base.kinds k false
  sub _ := k.dom_mono _ Finset.subset_union_right
  markClosed _ := k.markClosed ..
  grade_mono st a := a.mono (Finset.union_subset_union (by rfl) st)

end Frame
end OAI.NumberTheory.BSD.RADCOM.C05.Padded
