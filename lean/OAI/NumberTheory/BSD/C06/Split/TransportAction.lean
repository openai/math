module

public import OAI.NumberTheory.BSD.C06.Split.TransportDefs
public import OAI.NumberTheory.BSD.C06.Split.LabelAction
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Compose
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Cells and labels through a transport

For cells the action of an exact transport is straightforward (apply
to both cuts, or to projector). API for operations, and for limits.

For labels the action is a limit notion. We give some basic operations
just using the twin Portmanteau inequalities in the definition. Richer
results (existence, uniqueness etc., with topological hypotheses) can
then be built from the generic RelUltra API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open BSD Filter
open scoped Topology

variable {ι : Type*} {C : ι → Stage} {D : Stage}
variable [∀ i, (C i).Full] [D.Full] {P : Transport C D} [P.Exact]
variable {X Y : ∀ i, (C i).Obj} {x y : D.Obj} {l : P.Link X x} {m : P.Link Y y}
variable {p q : ∀ i, Cell (X i).Cut} {p' q' : Cell x.Cut}
variable {r : ∀ i, Cell (Y i).Cut} {r' : Cell y.Cut}
variable {V : ∀ i, (X i).Cut} {v : x.Cut}
variable {f : ∀ i, X i ⟶ₒ Y i} {f' : x ⟶ₒ y}
variable {U : Ultrafilter ι} {s : ι → ℝ}

namespace Link

theorem cutTransfer (l : P.Link X x) : CutTransfer l.cut where
  bot := l.cut_bot
  top := l.cut_top
  inf := l.cut_inf
  sup := l.cut_sup

theorem cutLimit (l : P.Link X x) (h : P.Limit U s) : CutLimit U s l.cut where
  toCutTransfer := l.cutTransfer
  nonneg := Eventually.of_forall fun i => (h.scale_pos i).le
  tendsto_len V := h.tendsto_len (l.rel_cut V)

theorem rel_cell (l : P.Link X x) (p : ∀ i, Cell (X i).Cut) : l.relCell p (l.cell p) := rfl

namespace relCell

theorem eq (h : l.relCell p p') : l.cell p = p' := h

theorem unique (h : l.relCell p p') (k : l.relCell p q') : p' = q' :=
  h.eq.symm.trans k.eq

theorem congr (h : l.relCell p p') (e : ∀ i, p i = q i) : l.relCell q p' :=
  funext e ▸ h

theorem congr_eq (h : l.relCell p p') (k : l.relCell q q')
    (e : ∀ i, p i = q i) : p' = q' :=
  (h.congr e).unique k

theorem of_yes_no (hy : l.relCut (fun i => (p i).yes) p'.yes)
    (hn : l.relCut (fun i => (p i).no) p'.no) :
    l.relCell p p' := by rw [relCell, cell, hy.eq, hn.eq, Cell.split_yes_no]

private theorem yes_proj (h : l.relHom l (fun i => (p i).proj) p'.proj) :
    l.relCut (fun i => (p i).yes) p'.yes := by
  simpa only [Cell.range_proj] using h.range

private theorem no_proj (h : l.relHom l (fun i => (p i).proj) p'.proj) :
    l.relCut (fun i => (p i).no) p'.no := by
  simpa only [Cell.ker_proj] using h.ker

theorem of_proj (h : l.relHom l (fun i => (p i).proj) p'.proj) : l.relCell p p' :=
  of_yes_no (yes_proj h) (no_proj h)

@[xfer] theorem proj (h : l.relCell p p') :
    l.relHom l (fun i => (p i).proj) p'.proj := by
  let e := l.map l fun i => (p i).proj
  have he := l.rel_map l fun i => (p i).proj
  have sq : e * e = e := (he.comp he).congr_eq he fun i => (p i).proj_sq
  have g : l.relHom l (fun i => (p i).proj) (Cell.ofProj e).proj :=
    (Cell.proj_ofProj sq).symm
  exact ((of_proj g).unique h) ▸ g

@[xfer] theorem yes (h : l.relCell p p') : l.relCut (fun i => (p i).yes) p'.yes :=
  yes_proj h.proj

@[xfer] theorem no (h : l.relCell p p') : l.relCut (fun i => (p i).no) p'.no :=
  no_proj h.proj

@[xfer] theorem compl (h : l.relCell p p') : l.relCell (fun i => (p i)ᶜ) p'ᶜ :=
  .of_yes_no h.no h.yes

@[xfer] theorem image (h : l.relCell p p') (k : l.relCut V v) :
    l.relCut (fun i => (p i).image (V i)) (p'.image v) :=
  (k.sup h.no).inf h.yes

theorem le (h : l.relCell p p') (k : l.relCell q q') (hp : ∀ i, p i ≤ q i) : p' ≤ q' :=
  ⟨h.yes.le k.yes fun i => (hp i).1, k.no.le h.no fun i => (hp i).2⟩

theorem intertwines (h : l.relCell p p') (hf : l.relHom m f f') (k : m.relCell r r')
    (hp : ∀ i, (p i).Intertwines (f i) (r i)) : p'.Intertwines f' r' :=
  ⟨(hf.map h.yes).le k.yes fun i => (hp i).1, (hf.map h.no).le k.no fun i => (hp i).2⟩

theorem preserves (h : l.relCell p p') (k : l.relCut V v)
    (hp : ∀ i, (p i).Preserves (V i)) : p'.Preserves v :=
  Cell.preserves_iff_image.mpr ((h.image k).le k fun i => (hp i).image_le)

theorem comm (h : l.relCell p p') (k : l.relCell q q')
    (hp : ∀ i, (p i).Comm (q i)) : p'.Comm q' :=
  ⟨h.preserves k.yes fun i => (hp i).1, h.preserves k.no fun i => (hp i).2⟩

@[xfer] theorem meet (h : l.relCell p p') (k : l.relCell q q') (hp : ∀ i, (p i).Comm (q i)) :
    l.relCell (fun i => (p i).meet (q i)) (p'.meet q') := by
  apply of_proj
  rw [(h.comm k hp).proj_meet]
  exact (h.proj.comp k.proj).congr fun i => (hp i).proj_meet.symm

@[xfer] theorem join (h : l.relCell p p') (k : l.relCell q q') (hp : ∀ i, (p i).Comm (q i)) :
    l.relCell (fun i => (p i).join (q i)) (p'.join q') :=
  (h.compl.meet k.compl fun i => (hp i).compl_left.compl_right).compl

@[xfer] theorem iso {e : ∀ i, X i ≅ₒ Y i} {e' : x ≅ₒ y}
    (h : l.relCell p p') (he : l.relIso m e e') :
    m.relCell (fun i => (p i).iso (e i)) (p'.iso e') := by
  apply of_proj
  simp only [Cell.proj_iso]
  exact he.hom.comp (h.proj.comp he.symm.hom)

theorem relink (h : l.relCell p p') (e : x ≅ₒ y) :
    (l.relink e).relCell p (p'.iso e) := by
  simpa only [Cell.iso_refl] using h.iso (l.rel_relink e)

theorem change (h : l.relCell p p') (n : P.Link X y) :
    n.relCell p (p'.iso (l.change n)) := by
  simpa only [Cell.iso_refl] using h.iso (l.rel_change n)

variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]

@[xfer] theorem left (h : l.relCell p p') (m : P.Link Y y) :
    (l.tens m).relCell (fun i => (p i).left (Y i)) (p'.left y) := by
  apply of_proj
  simp only [Cell.proj_left]
  exact h.proj.tens m.rel_id

@[xfer] theorem right (h : m.relCell r r') (l : P.Link X x) :
    (l.tens m).relCell (fun i => (r i).right (X i)) (r'.right x) := by
  apply of_proj
  simp only [Cell.proj_right]
  exact l.rel_id.tens h.proj

end relCell

variable (l p p')

@[xfer] theorem rel_top_cell : l.relCell (fun _ => ⊤) ⊤ :=
  .of_yes_no l.rel_top l.rel_bot

@[xfer] theorem rel_bot_cell : l.relCell (fun _ => ⊥) ⊥ :=
  .of_yes_no l.rel_bot l.rel_top

theorem relCell_iff_proj :
    l.relCell p p' ↔ l.relHom l (fun i => (p i).proj) p'.proj :=
  ⟨relCell.proj, relCell.of_proj⟩

theorem relCell_iff_yes_no : l.relCell p p' ↔
    l.relCut (fun i => (p i).yes) p'.yes ∧ l.relCut (fun i => (p i).no) p'.no :=
  ⟨fun h => ⟨h.yes,h.no⟩, fun h => .of_yes_no h.1 h.2⟩

@[simp] theorem yes_cell : (l.cell p).yes = l.cut (fun i => (p i).yes) :=
  (l.rel_cell p).yes.eq.symm

@[simp] theorem no_cell : (l.cell p).no = l.cut (fun i => (p i).no) :=
  (l.rel_cell p).no.eq.symm

@[simp] theorem proj_cell : (l.cell p).proj = l.map l (fun i => (p i).proj) :=
  (l.rel_cell p).proj.eq.symm

@[simp] theorem relink_cell (e : x ≅ₒ y) :
    (l.relink e).cell p = (l.cell p).iso e :=
  ((l.rel_cell p).relink e).eq

@[simp] theorem change_cell (n : P.Link X y) :
    (l.cell p).iso (l.change n) = n.cell p :=
  ((l.rel_cell p).change n).eq.symm

end Link

namespace Limit
open HeckeWeil.AR

variable (hl : P.Limit U s)
include hl

theorem tendsto_dist_cell (h : l.relCell p p') (k : l.relCell q q') :
    Tendsto (fun i => s i * dist (p i) (q i)) U (𝓝 (dist p' q')) := by
  simp only [Cell.dist_eq_max, dist_eq_d1]
  refine ((hl.tendsto_d1 h.yes k.yes).max (hl.tendsto_d1 h.no k.no)).congr fun i => ?_
  exact (mul_max_of_nonneg _ _ (hl.scale_pos i).le).symm

theorem cell_eq_iff (h : l.relCell p p') (k : l.relCell q q') :
    p' = q' ↔ Tendsto (fun i => s i * dist (p i) (q i)) U (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun e => e ▸ hl.tendsto_dist_cell h k, tendsto_nhds_unique (hl.tendsto_dist_cell h k)⟩

theorem cell_congr (h : l.relCell p p') (e : ∀ᶠ i in U, p i = q i) : l.relCell q p' :=
  .of_proj (hl.hom_congr h.proj (e.mono fun _ => congrArg _))

theorem cell_eq (h : l.relCell p p') (k : l.relCell q q')
    (e : ∀ᶠ i in U, p i = q i) : p' = q' :=
  (hl.cell_congr h e).unique k

theorem cell_intertwines (h : l.relCell p p') (hf : l.relHom m f f') (k : m.relCell r r')
    (hp : ∀ᶠ i in U, (p i).Intertwines (f i) (r i)) : p'.Intertwines f' r' :=
  ⟨hl.le (hf.map h.yes) k.yes (hp.mono fun _ h => h.1),
    hl.le (hf.map h.no) k.no (hp.mono fun _ h => h.2)⟩

theorem cell_preserves (h : l.relCell p p') (k : l.relCut V v)
    (hp : ∀ᶠ i in U, (p i).Preserves (V i)) : p'.Preserves v :=
  Cell.preserves_iff_image.mpr (hl.le (h.image k) k (hp.mono fun _ h => h.image_le))

theorem cell_comm (h : l.relCell p p') (k : l.relCell q q')
    (hp : ∀ᶠ i in U, (p i).Comm (q i)) : p'.Comm q' :=
  ⟨hl.cell_preserves h k.yes (hp.mono fun _ h => h.1),
    hl.cell_preserves h k.no (hp.mono fun _ h => h.2)⟩

theorem cell_meet (h : l.relCell p p') (k : l.relCell q q')
    (hp : ∀ᶠ i in U, (p i).Comm (q i)) :
    l.relCell (fun i => (p i).meet (q i)) (p'.meet q') := by
  apply Link.relCell.of_proj
  rw [(hl.cell_comm h k hp).proj_meet]
  exact hl.hom_congr (h.proj.comp k.proj) (hp.mono fun _ h => h.proj_meet.symm)

end Limit
end OAI.NumberTheory.ShaFiniteness.Stage.Transport

/-! ## Label action -/

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open BSD Filter

variable {ι : Type*} {C : ι → Stage} {A : Stage}
variable [∀ i, (C i).Full] [A.Full] {T : Transport C A} [T.Exact]
variable {X : ∀ i, (C i).Obj} {x : A.Obj} {t : T.Link X x}
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {u u₀ : ∀ i, Label (X i).Cut α} {u' : Label x.Cut α}

section

variable {κ : Type*} {D : κ → Stage} {E : Stage}
variable [∀ j, (D j).Full] [E.Full] {B : Transport D E} [B.Exact]
variable {Y : ∀ j, (D j).Obj} {y : E.Obj} {b : B.Link Y y}
variable {R : AddFun A E} {r : R.Link x y}
variable {v : ∀ j, Label (Y j).Cut α} {v' : Label y.Cut α}

namespace Link

/-- Naturality of label transport, forward direction.
It suffices that corresponding source events lift horizontally
and the lifts are related through `r`. -/
theorem relLabel.vertical [R.RExact] [R.Scaling]
    (ht : t.relLabel u u') (hr : r.relLabel u' v')
    (h : ∀ s, r.relCell (t.cell fun i => (u i).cell s) (b.cell fun j => (v j).cell s)) :
    b.relLabel v v' := by
  have e (s : Set α) : r.relCut (t.cut fun i => (u i).ev s) (b.cut fun j => (v j).ev s) := by
    simpa only [yes_cell, Label.yes_cell] using (h s).yes
  exact ⟨fun s hs => (e s).le (hr.ev s) (ht.closed_le s hs),
    fun s hs => (hr.ev s).le (e s) (ht.open_le s hs)⟩

theorem relLabel_vertical_iff [R.RExact] [R.Scaling] [R.Faithful]
    (hr : r.relLabel u' v')
    (h : ∀ s, r.relCell (t.cell fun i => (u i).cell s) (b.cell fun j => (v j).cell s)) :
    b.relLabel v v' ↔ t.relLabel u u' := by
  refine ⟨fun hb => ?_, fun ht => ht.vertical hr h⟩
  have e (s : Set α) : r.relCut (t.cut fun i => (u i).ev s) (b.cut fun j => (v j).ev s) := by
    simpa only [yes_cell, Label.yes_cell] using (h s).yes
  exact ⟨fun s hs => ((e s).le_iff (hr.ev s)).mp (hb.closed_le s hs),
    fun s hs => ((hr.ev s).le_iff (e s)).mp (hb.open_le s hs)⟩

end Link

namespace Square

variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)}
variable {σ : Square ρ L R T B} {l : ∀ j, (L j).Link (X (ρ j)) (Y j)}
variable {p : ∀ i, Cell (X i).Cut} {q : ∀ j, Cell (Y j).Cut}
variable {p' : Cell x.Cut} {q' : Cell y.Cut}

theorem Compat.relCell (h : σ.Compat l r t b)
    (ht : t.relCell p p') (hl : ∀ j, (l j).relCell (p (ρ j)) (q j)) :
    r.relCell p' q' ↔ b.relCell q q' := by
  rw [AddFun.Link.relCell_iff_proj, Link.relCell_iff_proj]
  exact h.relHom h ht.proj fun j => (hl j).proj

theorem Compat.cell (h : σ.Compat l r t b)
    (hl : ∀ j, (l j).relCell (p (ρ j)) (q j)) :
    r.relCell (t.cell p) (b.cell q) :=
  (h.relCell (t.rel_cell p) hl).mpr (b.rel_cell q)

variable [R.RExact] [R.Scaling] [∀ j, (L j).RExact] [∀ j, (L j).Scaling]

theorem Compat.bottom_relLabel (h : σ.Compat l r t b)
    (ht : t.relLabel u u') (hl : ∀ j, (l j).relLabel (u (ρ j)) (v j)) (hr : r.relLabel u' v') :
    b.relLabel v v' :=
  ht.vertical hr fun s =>
    h.cell (fun j => (hl j).cell s)

theorem Compat.vertical_relLabel_iff [R.Faithful] (h : σ.Compat l r t b)
    (hl : ∀ j, (l j).relLabel (u (ρ j)) (v j)) (hr : r.relLabel u' v') :
    b.relLabel v v' ↔ t.relLabel u u' :=
  Link.relLabel_vertical_iff hr fun s =>
    h.cell (fun j => (hl j).cell s)

end Square
end

namespace Link

variable {Y : ∀ i, (C i).Obj} {y : A.Obj} {m : T.Link Y y}
variable {U : Ultrafilter ι} {s : ι → ℝ}

theorem relLabel.congr (h : t.relLabel u u') (e : ∀ i, u i = u₀ i) :
    t.relLabel u₀ u' := funext e ▸ h

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Transport.Limit.label_congr (hl : T.Limit U s)
    (h : t.relLabel u u') (e : ∀ᶠ i in U, u i = u₀ i) :
    t.relLabel u₀ u' := by
  have k (a : Set α) : t.cut (fun i => (u₀ i).ev a) = t.cut (fun i => (u i).ev a) :=
    hl.congr (t.rel_cut _) (e.mono fun i h => by rw [h])
  exact ⟨fun a ha => (k a).trans_le (h.closed_le a ha),
    fun a ha => (h.open_le a ha).trans_eq (k a).symm⟩

theorem relLabel.of_ev (h : ∀ a, t.relCut (fun i => (u i).ev a) (u'.ev a)) :
    t.relLabel u u' :=
  ⟨fun a _ => (h a).eq.le, fun a _ => (h a).eq.ge⟩

@[xfer] theorem relLabel.iso {e : ∀ i, X i ≅ₒ Y i} {e' : x ≅ₒ y}
    (h : t.relLabel u u') (he : t.relIso m e e') :
    m.relLabel (fun i => (u i).iso (e i)) (u'.iso e') := by
  refine h.vertical (u'.rel_iso e') fun a => ?_
  simp only [Label.cell_iso]
  rw [((t.rel_cell _).iso he).eq]
  exact Cell.rel_iso ..

theorem relLabel.relink (h : t.relLabel u u') (e : x ≅ₒ y) :
    (t.relink e).relLabel u (u'.iso e) := by
  simpa only [Label.iso_refl] using h.iso (t.rel_relink e)

theorem relLabel.change (h : t.relLabel u u') (n : T.Link X y) :
    n.relLabel u (u'.iso (t.change n)) := by
  simpa only [Label.iso_refl] using h.iso (t.rel_change n)

variable [∀ i, (C i).Tensor] [A.Tensor]
variable [∀ i, (C i).TensorVol] [A.TensorVol] [T.Monoidal]

@[xfer] theorem relLabel.left (h : t.relLabel u u') (m : T.Link Y y) :
    (t.tens m).relLabel (fun i => (u i).left (Y i)) (u'.left y) := by
  refine h.vertical (u'.rel_left y) fun a => ?_
  simp only [Label.cell_left]
  rw [((t.rel_cell _).left m).eq]
  exact Cell.rel_left ..

@[xfer] theorem relLabel.right (h : t.relLabel u u') (m : T.Link Y y) :
    (m.tens t).relLabel (fun i => (u i).right (Y i)) (u'.right y) := by
  refine h.vertical (u'.rel_right y) fun a => ?_
  simp only [Label.cell_right]
  rw [((t.rel_cell _).right m).eq]
  exact Cell.rel_right ..

end Link

namespace Accompanies

variable {E : Stage} [E.Full] {F : AddFun E A} {G : ∀ i, AddFun E (C i)}
variable {a : T.Accompanies F G} {Y : E.Obj}
variable {l : ∀ i, (G i).Link Y (X i)} {r : F.Link Y x}

theorem Compat.relCell (h : a.Compat l r t)
    {p : Cell Y.Cut} {q : ∀ i, Cell (X i).Cut} {q' : Cell x.Cut}
    (hl : ∀ i, (l i).relCell p (q i)) (hr : r.relCell p q') :
    t.relCell q q' :=
  .of_proj (h.relHom h (fun i => (hl i).proj) hr.proj)

theorem Compat.cell (h : a.Compat l r t) (p : Cell Y.Cut) :
    t.relCell (fun i => (l i).cell p) (r.cell p) :=
  h.relCell (fun i => (l i).rel_cell p) (r.rel_cell p)

theorem rel_cell (a : T.Accompanies F G) (p : Cell Y.Cut) :
    (a.app Y).relCell (fun i => (G i).cell p) (F.cell p) :=
  (a.compat_app Y).relCell (fun i => p.rel_functor (G i)) (p.rel_functor F)

variable [F.RExact] [F.Scaling] [∀ i, (G i).RExact] [∀ i, (G i).Scaling]

theorem Compat.relLabel (h : a.Compat l r t) {w : Label Y.Cut α}
    (hl : ∀ i, (l i).relLabel w (u i)) (hr : r.relLabel w u') :
    t.relLabel u u' :=
  .of_ev fun s => h.relCut (fun i => (hl i).ev s) (hr.ev s)

theorem Compat.label (h : a.Compat l r t) (w : Label Y.Cut α) :
    t.relLabel (fun i => (l i).label w) (r.label w) :=
  h.relLabel (fun i => (l i).rel_label w) (r.rel_label w)

theorem rel_label (a : T.Accompanies F G) (w : Label Y.Cut α) :
    (a.app Y).relLabel (fun i => (G i).label w) (F.label w) :=
  (a.compat_app Y).relLabel (fun i => w.rel_functor (G i)) (w.rel_functor F)

end Accompanies

namespace Composes

variable {κ : Type*} {τ : ι → Type*} {D : κ → Stage} [∀ k, (D k).Full]
variable {ρ : ∀ i, τ i → κ} {Q : ∀ i, Transport (fun j => D (ρ i j)) (C i)}
variable {R : Transport D A} [∀ i, (Q i).Exact] [R.Exact]
variable (a : T.Composes ρ Q R) {Y : ∀ k, (D k).Obj}
variable {l : ∀ i, (Q i).Link (fun j => Y (ρ i j)) (X i)}

theorem relCell {p : ∀ k, Cell (Y k).Cut} {q : ∀ i, Cell (X i).Cut} {q' : Cell x.Cut}
    (hl : ∀ i, (l i).relCell (fun j => p (ρ i j)) (q i)) (ht : t.relCell q q') :
    (a.link l t).relCell p q' :=
  .of_proj (a.relHom (fun i => (hl i).proj) ht.proj)

theorem relLabel {v : ∀ k, Label (Y k).Cut α}
    (hl : ∀ i, (l i).relLabel (fun j => v (ρ i j)) (u i)) (ht : t.relLabel u u') :
    (a.link l t).relLabel v u' where
  closed_le s hs := by
    rw [link_cut]
    exact le_trans (t.cut_mono fun i => (hl i).closed_le s hs) (ht.closed_le s hs)
  open_le s hs := by
    rw [link_cut]
    exact le_trans (ht.open_le s hs) (t.cut_mono fun i => (hl i).open_le s hs)

end Composes

section
variable {κ : Type*} {D : κ → Stage} [∀ k, (D k).Full] {Y : ∀ k, (D k).Obj}
variable {ρ : ι → κ} {L : ∀ i, AddFun (D (ρ i)) (C i)} [∀ i, (L i).Exact]
variable {l : ∀ i, (L i).Link (Y (ρ i)) (X i)}

theorem preLink_relCell {p : ∀ k, Cell (Y k).Cut} {q : ∀ i, Cell (X i).Cut} {q' : Cell x.Cut}
    (hl : ∀ i, (l i).relCell (p (ρ i)) (q i)) (ht : t.relCell q q') :
    (T.preLink ρ L l t).relCell p q' :=
  .of_proj (preLink_relHom (fun i => (hl i).proj) ht.proj)

variable [∀ i, (L i).Scaling] {v : ∀ k, Label (Y k).Cut α}

theorem preLink_relLabel_iff (hl : ∀ i, (l i).relLabel (v (ρ i)) (u i)) :
    (T.preLink ρ L l t).relLabel v u' ↔ t.relLabel u u' :=
  ((T.preLink_compat ρ L l t).vertical_relLabel_iff hl (AddFun.Link.id_label u')).symm

theorem preLink_relLabel (hl : ∀ i, (l i).relLabel (v (ρ i)) (u i)) (ht : t.relLabel u u') :
    (T.preLink ρ L l t).relLabel v u' :=
  (preLink_relLabel_iff hl).mpr ht

end

namespace Link

variable {D : Stage} [D.Full] {F : AddFun A D} [F.Exact] {y : D.Obj} {r : F.Link x y}

theorem relCell.post {p : ∀ i, Cell (X i).Cut} {p' : Cell x.Cut} {q' : Cell y.Cut}
    (ht : t.relCell p p') (hr : r.relCell p' q') :
    (t.post r).relCell p q' :=
  .of_proj (ht.proj.post hr.proj)

variable [F.Scaling] {v' : Label y.Cut α}

theorem relLabel.post (ht : t.relLabel u u') (hr : r.relLabel u' v') :
    (t.post r).relLabel u v' :=
  (t.post_compat r).bottom_relLabel ht (fun i => AddFun.Link.id_label (u i)) hr

theorem post_relLabel_iff [F.Faithful] (hr : r.relLabel u' v') :
    (t.post r).relLabel u v' ↔ t.relLabel u u' :=
  (t.post_compat r).vertical_relLabel_iff (fun i => AddFun.Link.id_label (u i)) hr

end Link
end OAI.NumberTheory.ShaFiniteness.Stage.Transport
