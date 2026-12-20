module

public import OAI.NumberTheory.BSD.C06.Split.Defs
public import OAI.NumberTheory.BSD.Cat.IsoLink

/-!
# Basis of action API for cells and labels

We have several actions (additive functors, isomorphisms, left and right
cylinders). This file reduces each action to an instance of the
additive functor *link relation*. E.g., for a label `p` on `X` and
`e : X ≅ₒ Y`, we have `p.rel_iso e : e.toLink.relLabel p (p.iso e)`.
Use these with method calls on the relations (`.unique`, and e.g.
`.comm` later).

Statements here are independent of hypotheses that ensure the intended
semantics of the actions. See subsequent files.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD

variable {C D : Stage} [C.Full] [D.Full] {X Y : C.Obj} {x : D.Obj}
variable {F G : AddFun C D} {l : F.Link X x}
variable {α : Type*} [MeasurableSpace α]

/-! ### Cell -/

section

variable {p q : Cell X.Cut} {p' q' : Cell x.Cut}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace Link

theorem rel_cell (l : F.Link X x) (p : Cell X.Cut) : l.relCell p (l.cell p) := rfl

theorem relCell.eq (h : l.relCell p p') : l.cell p = p' := h

theorem relCell.unique (h : l.relCell p p') (k : l.relCell p q') : p' = q' :=
  h.eq.symm.trans k.eq

theorem relCell.congr_eq (h : l.relCell p p') (k : l.relCell q q') (e : p = q) : p' = q' :=
  h.unique (e.symm ▸ k)

@[simp] theorem pull_cell (l : F.Link X x) (e : G.NatIso F) (p : Cell X.Cut) :
    (l.pull e).cell p = l.cell p := by
  unfold cell
  rw [show (l.pull e).cut = l.cut from funext (l.pull_cut e)]

@[simp] theorem pull_relCell (l : F.Link X x) (e : G.NatIso F) (p : Cell X.Cut)
    (p' : Cell x.Cut) : (l.pull e).relCell p p' ↔ l.relCell p p' := by
  simp only [relCell, pull_cell]

end Link

@[simp] theorem root_cell (F : AddFun C D) (p : Cell X.Cut) :
    (F.root X).cell p = F.cell p := by
  unfold Link.cell cell
  rw [show (F.root X).cut = F.cut from funext (F.root_cut)]

theorem root_rel_cell (F : AddFun C D) (p : Cell X.Cut) :
    (F.root X).relCell p (F.cell p) :=
  F.root_cell p

theorem Link.relCell.root_eq {p' : Cell (F.obj X).Cut} (h : (F.root X).relCell p p') :
    F.cell p = p' :=
  (F.root_rel_cell p).unique h

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

@[simp] theorem OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso.toLink_cell (e : X ≅ₒ Y) (p : Cell X.Cut) :
    e.toLink.cell p = p.iso e := by
  unfold AddFun.Link.cell Cell.iso
  rw [show e.toLink.cut = e.hom.map from funext e.toLink_cut]

namespace OAI.NumberTheory.BSD.Cell

variable (p)

theorem rel_iso (e : X ≅ₒ Y) : e.toLink.relCell p (p.iso e) :=
  e.toLink_cell p

theorem rel_functor (F : AddFun C D) : (F.root X).relCell p (F.cell p) :=
  F.root_rel_cell p

variable [C.Tensor]

theorem rel_left (Y : C.Obj) : (Y.tensRight.root X).relCell p (p.left Y) :=
  p.rel_functor Y.tensRight

theorem rel_right (Y : C.Obj) : (Y.tensLeft.root X).relCell p (p.right Y) :=
  p.rel_functor Y.tensLeft

end OAI.NumberTheory.BSD.Cell

end

/-! ### Label -/

section

variable {p q : Label X.Cut α} {p' q' : Label x.Cut α}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace Link

theorem rel_label (l : F.Link X x) (p : Label X.Cut α) : l.relLabel p (l.label p) := rfl

theorem relLabel.eq (h : l.relLabel p p') : l.label p = p' := h

theorem relLabel.unique (h : l.relLabel p p') (k : l.relLabel p q') : p' = q' :=
  h.eq.symm.trans k.eq

theorem relLabel.congr_eq (h : l.relLabel p p') (k : l.relLabel q q') (e : p = q) : p' = q' :=
  h.unique (e.symm ▸ k)

@[simp] theorem pull_label (l : F.Link X x) (e : G.NatIso F) (p : Label X.Cut α) :
    (l.pull e).label p = l.label p := by
  unfold label
  rw [show (l.pull e).cut = l.cut from funext (l.pull_cut e)]

@[simp] theorem pull_relLabel (l : F.Link X x) (e : G.NatIso F) (p : Label X.Cut α)
    (p' : Label x.Cut α) : (l.pull e).relLabel p p' ↔ l.relLabel p p' := by
  simp only [relLabel, pull_label]

end Link

@[simp] theorem root_label (F : AddFun C D) (p : Label X.Cut α) :
    (F.root X).label p = F.label p := by
  unfold Link.label label
  rw [show (F.root X).cut = F.cut from funext (F.root_cut)]

theorem root_rel_label (F : AddFun C D) (p : Label X.Cut α) :
    (F.root X).relLabel p (F.label p) :=
  F.root_label p

theorem Link.relLabel.root_eq {p' : Label (F.obj X).Cut α} (h : (F.root X).relLabel p p') :
    F.label p = p' :=
  (F.root_rel_label p).unique h

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

@[simp] theorem OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso.toLink_label (e : X ≅ₒ Y) (p : Label X.Cut α) :
    e.toLink.label p = p.iso e := by
  unfold AddFun.Link.label Label.iso
  rw [show e.toLink.cut = e.hom.map from funext e.toLink_cut]

namespace OAI.NumberTheory.BSD.Label

variable (p)

theorem rel_iso (e : X ≅ₒ Y) : e.toLink.relLabel p (p.iso e) :=
  e.toLink_label p

theorem rel_functor (F : AddFun C D) : (F.root X).relLabel p (F.label p) :=
  F.root_rel_label p

variable [C.Tensor]

theorem rel_left (Y : C.Obj) : (Y.tensRight.root X).relLabel p (p.left Y) :=
  p.rel_functor Y.tensRight

theorem rel_right (Y : C.Obj) : (Y.tensLeft.root X).relLabel p (p.right Y) :=
  p.rel_functor Y.tensLeft

end OAI.NumberTheory.BSD.Label

end
