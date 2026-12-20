module

public import OAI.NumberTheory.BSD.C08.Slot.LabelDefs
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs
public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.BSD.Prob.Label.Embed
public import OAI.NumberTheory.BSD.Prob.Label.Proj
import OAI.NumberTheory.BSD.C06.Split.CellAction

/-!
# Cell and label actions at slots

Slot actions respect label operations because `p.cut` is a scaling
embedding. See also `IsCutHom` and `Label.embed`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open BSD MeasureTheory

variable {C : Stage} [C.Full] [C.Tensor]
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {X Y Z S : C.Obj}

variable (p : Slot X Y)

theorem rel_cell (a : Cell X.Cut) : (facLink p.fac).relCell a (p.cell a) :=
  rfl

theorem rel_label (x : Label X.Cut α) : (facLink p.fac).relLabel x (p.label x) :=
  rfl

@[simp]
theorem yes_cell (a : Cell X.Cut) : (p.cell a).yes = p.cut a.yes :=
  (facLink p.fac).yes_cell a

@[simp]
theorem no_cell (a : Cell X.Cut) : (p.cell a).no = p.cut a.no :=
  (facLink p.fac).no_cell a

@[simp]
theorem proj_cell (a : Cell X.Cut) : (p.cell a).proj = p.end a.proj :=
  (facLink p.fac).proj_cell a

variable [C.TensorVol]

attribute [local instance] Stage.tensorFlat_of_vol

theorem Backed.embed {p : Slot X Y} (h : p.Backed S) : ShaFiniteness.Embed S.vol p.cut where
  nonneg := S.vol_nonneg
  top := p.cut_top
  mono := p.cut_mono
  len_eq U := (h.len_cut U).trans (mul_comm _ _)
  inf := p.cut_inf

theorem embed : ShaFiniteness.Embed p.aux.vol p.cut :=
  p.backed_aux.embed

theorem isCutHom : IsCutHom p.cut :=
  p.embed.isCutHom

/-! ## Cells -/

theorem cell_injective (hy : 0 < Y.vol) : Function.Injective p.cell :=
  p.isCutHom.push_injective (p.cut_injective hy)

@[simp]
theorem id_cell (a : Cell X.Cut) : (id X).cell a = a := by
  ext <;> simp only [yes_cell, no_cell, id_cut]

@[simp]
theorem comp_cell (q : Slot Y Z) (p : Slot X Y) (a : Cell X.Cut) :
    (q.comp p).cell a = q.cell (p.cell a) := by
  ext <;> simp only [yes_cell, no_cell, comp_cut]

@[simp]
theorem left_cell (a : Cell X.Cut) (Y : C.Obj) :
    (left X Y).cell a = a.left Y := by
  ext <;> simp only [yes_cell, no_cell, left_cut, Cell.yes_left, Cell.no_left]

@[simp]
theorem right_cell (X : C.Obj) (a : Cell Y.Cut) :
    (right X Y).cell a = a.right X := by
  ext <;> simp only [yes_cell, no_cell, right_cut, Cell.yes_right, Cell.no_right]

@[simp]
theorem iso_cell (e : X ≅ₒ Y) (a : Cell X.Cut) :
    (iso e).cell a = a.iso e := by
  ext <;> simp only [yes_cell, no_cell, iso_cut, Cell.yes_iso, Cell.no_iso]

theorem _root_.OAI.NumberTheory.BSD.Cell.Comm.slot {a b : Cell X.Cut} (h : a.Comm b) :
    (p.cell a).Comm (p.cell b) :=
  p.isCutHom.push_comm h

theorem comm_cell_iff (hy : 0 < Y.vol) {a b : Cell X.Cut} :
    (p.cell a).Comm (p.cell b) ↔ a.Comm b :=
  p.isCutHom.push_comm_iff (p.cut_injective hy)

theorem Apart.comm_cell {p : Slot X Z} {q : Slot Y Z} (h : p.Apart q)
    (a : Cell X.Cut) (b : Cell Y.Cut) : (p.cell a).Comm (q.cell b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  rw [comp_cell, comp_cell, left_cell, right_cell]
  exact (a.comm_left_right b).slot s

/-! ## Labels -/

theorem label_eq_embed (x : Label X.Cut α) : p.label x = x.embed p.embed :=
  rfl

theorem label_spec (x : Label X.Cut α) : x.Push p.cut (p.label x) :=
  x.embed_spec p.embed

@[simp]
theorem ev_label (x : Label X.Cut α) (s : Set α) :
    (p.label x).ev s = p.cut (x.ev s) :=
  (p.label_spec x).ev s

@[simp]
theorem cell_label (x : Label X.Cut α) (s : Set α) :
    (p.label x).cell s = p.cell (x.cell s) :=
  (p.label_spec x).cell s

@[simp]
theorem proj_label (x : Label X.Cut α) (s : Set α) :
    (p.label x).proj s = p.end (x.proj s) := by
  rw [Label.proj, cell_label, proj_cell, Label.proj]

theorem mass_label (x : Label X.Cut α) :
    (p.label x).mass = ENNReal.ofReal p.aux.vol • x.mass :=
  x.mass_embed p.embed

theorem law_label (hy : 0 < Y.vol) (x : Label X.Cut α) :
    (p.label x).law = x.law :=
  x.law_embed p.embed (p.aux_vol_pos hy)

theorem map_label' (x : Label X.Cut α) {f : α → β} (hf : AEMeasurable f x.mass) :
    (p.label x).map f = p.label (x.map f) :=
  x.map_embed' p.embed hf

theorem map_label (x : Label X.Cut α) {f : α → β} (hf : Measurable f) :
    (p.label x).map f = p.label (x.map f) :=
  x.map_embed p.embed hf

theorem _root_.OAI.NumberTheory.BSD.Label.Comm.slot {x : Label X.Cut α} {y : Label X.Cut β} (h : x.Comm y) :
    (p.label x).Comm (p.label y) :=
  p.isCutHom.comm h

theorem comm_label_iff (hy : 0 < Y.vol) {x : Label X.Cut α} {y : Label X.Cut β} :
    (p.label x).Comm (p.label y) ↔ x.Comm y :=
  p.isCutHom.comm_iff (p.cut_injective hy)

theorem Apart.comm_label {p : Slot X Z} {q : Slot Y Z} (h : p.Apart q)
    (x : Label X.Cut α) (y : Label Y.Cut β) : (p.label x).Comm (q.label y) := by
  intro s t
  rw [cell_label, cell_label]
  exact h.comm_cell _ _

theorem label_injective (hy : 0 < Y.vol) :
    Function.Injective (p.label (α := α)) :=
  p.isCutHom.label_injective (p.cut_injective hy)

theorem exists_label (hy : 0 < Y.vol) (y : Label Y.Cut α)
    (h : ∀ s, MeasurableSet s → y.ev s ∈ Set.range p.cut) :
    ∃ x : Label X.Cut α, p.label x = y :=
  p.isCutHom.exists_label (p.cut_injective hy) y h

@[simp]
theorem id_label (x : Label X.Cut α) : (id X).label x = x :=
  Label.ext fun s _ => by rw [ev_label, id_cut]

@[simp]
theorem comp_label (q : Slot Y Z) (p : Slot X Y) (x : Label X.Cut α) :
    (q.comp p).label x = q.label (p.label x) :=
  Label.ext fun s _ => by rw [ev_label, ev_label, ev_label, comp_cut]

theorem of_label (e : X ⊗ₒ S ≅ₒ Y) (x : Label X.Cut α) :
    (of e).label x = (facLink e).label x := by
  unfold label AddFun.Link.label
  rw [show (of e).cut = (facLink e).cut from funext (of_cut_facLink e)]

@[simp]
theorem iso_label (e : X ≅ₒ Y) (x : Label X.Cut α) :
    (iso e).label x = x.iso e := by
  unfold label Label.iso
  rw [show (iso e).cut = e.hom.map from funext (iso_cut e)]

@[simp]
theorem left_label (x : Label X.Cut α) (Y : C.Obj) :
    (left X Y).label x = x.left Y := by
  unfold label Label.left AddFun.label
  rw [show (left X Y).cut = Y.tensRight.cut by ext1; rw [left_cut, Obj.tensRight_cut]]

@[simp]
theorem right_label (X : C.Obj) (x : Label Y.Cut α) :
    (right X Y).label x = x.right X := by
  unfold label Label.right AddFun.label
  rw [show (right X Y).cut = X.tensLeft.cut by ext1; rw [right_cut, Obj.tensLeft_cut]]

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
