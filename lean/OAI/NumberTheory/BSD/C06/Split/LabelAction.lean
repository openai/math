module

public import OAI.NumberTheory.BSD.C06.Split.CellAction
import OAI.NumberTheory.BSD.Prob.Label.Embed
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Additive functor action on labels

For right exact scaling functors (so in fact exact). Includes isomorphisms
and tensoring with a spectator (under TensorVol).

Many results are conveniently available via methods on relations:

* `(u.rel_left Y).comm (v.rel_left Y) h`
* `(u.rel_iso e).unique (...)`
* `(u.rel_iso e).comm_iff (v.rel_iso e)`
* `((l.rel_label u).map hf).eq`
* `((u.rel_functor F).map hf).root_eq`
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD OAI.NumberTheory.HeckeWeil.AR MeasureTheory

/-! ## Transfer -/

section

variable {C D : Stage} [C.Full] [D.Full]
variable {X Y : C.Obj} {x y : D.Obj} {F : AddFun C D}
variable {l : F.Link X x} {m : F.Link Y y}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {u : Label X.Cut α} {u' : Label x.Cut α}
variable {v : Label X.Cut β} {v' : Label x.Cut β}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

theorem relLabel.of_push (h : u.Push l.cut u') : l.relLabel u u' :=
  h.eq_push'.symm

theorem relLabel.of_ev (h : ∀ s, MeasurableSet s → l.relCut (u.ev s) (u'.ev s)) :
    l.relLabel u u' :=
  of_push fun s hs => (h s hs).eq.symm

theorem relLabel.of_rel (h : u.Rel l.relCell u') : l.relLabel u u' :=
  of_ev fun s hs => (h s hs).yes

variable [F.RExact] [F.Scaling]

theorem push_label (l : F.Link X x) (u : Label X.Cut α) : u.Push l.cut (l.label u) := by
  apply Label.choose_spec (p := u.Push l.cut) (h := l.labelValuesNonempty u)
  obtain ⟨c,e⟩ := l.exists_embed
  exact ⟨_, u.embed_spec e⟩

theorem relLabel.push (h : l.relLabel u u') : u.Push l.cut u' :=
  h.eq ▸ push_label l u

theorem relLabel_iff_push (l : F.Link X x) (u : Label X.Cut α) (u' : Label x.Cut α) :
    l.relLabel u u' ↔ u.Push l.cut u' :=
  ⟨relLabel.push, relLabel.of_push⟩

@[xfer] theorem relLabel.cell (h : l.relLabel u u') (s : Set α) :
    l.relCell (u.cell s) (u'.cell s) :=
  (h.push.cell s).symm

@[xfer] theorem relLabel.ev (h : l.relLabel u u') (s : Set α) :
    l.relCut (u.ev s) (u'.ev s) :=
  (h.cell s).yes

@[xfer] theorem relLabel.proj (h : l.relLabel u u') (s : Set α) :
    l.relHom l (u.proj s) (u'.proj s) :=
  (h.cell s).proj

theorem relLabel.rel (h : l.relLabel u u') : u.Rel l.relCell u' :=
  fun s _ => h.cell s

theorem relLabel_iff_cell (l : F.Link X x) (u : Label X.Cut α) (u' : Label x.Cut α) :
    l.relLabel u u' ↔ ∀ s, l.relCell (u.cell s) (u'.cell s) :=
  ⟨relLabel.cell, fun k => .of_rel fun s _ => k s⟩

theorem relLabel_iff_rel (l : F.Link X x) (u : Label X.Cut α) (u' : Label x.Cut α) :
    l.relLabel u u' ↔ u.Rel l.relCell u' :=
  ⟨relLabel.rel, relLabel.of_rel⟩

omit [F.RExact] [F.Scaling] in
@[xfer] theorem rel_const (l : F.Link X x) (a : α) :
    l.relLabel (.const a) (.const a) := by
  classical
  refine .of_ev fun s hs => ?_
  rw [Label.ev_const hs, Label.ev_const hs]
  split
  · exact l.rel_top
  · exact l.rel_bot

variable {w : Label Y.Cut α} {w' : Label y.Cut α} {f : X ⟶ₒ Y} {f' : x ⟶ₒ y}
variable {U : X.Cut} {U' : x.Cut}

namespace relLabel

theorem map' (h : l.relLabel u u') {g : α → β} (hg : AEMeasurable g u.mass) :
    l.relLabel (u.map g) (u'.map g) :=
  of_push (h.push.map' hg)

@[xfer] theorem map (h : l.relLabel u u') {g : α → β} (hg : Measurable g) :
    l.relLabel (u.map g) (u'.map g) :=
  h.map' hg.aemeasurable

theorem intertwines (h : l.relLabel u u') (hf : l.relHom m f f') (k : m.relLabel w w')
    (hu : u.Intertwines f w) : u'.Intertwines f' w' :=
  fun s hs => hf.map_le (h.ev s) (k.ev s) (hu s hs)

theorem preserves (h : l.relLabel u u') (k : l.relCut U U') (hu : u.Preserves U) :
    u'.Preserves U' :=
  fun s => (h.cell s).preserves k (hu s)

theorem comm (h : l.relLabel u u') (k : l.relLabel v v') (hu : u.Comm v) :
    u'.Comm v' :=
  fun s t => (h.cell s).comm (k.cell t) (hu s t)

variable [F.Faithful]

theorem eq_iff (h : l.relLabel u u') {v : Label X.Cut α} {v' : Label x.Cut α}
    (k : l.relLabel v v') : u' = v' ↔ u = v :=
  ⟨fun e => Label.ext fun s _ => ((h.ev s).eq_iff (k.ev s)).mp (by rw [e]), h.congr_eq k⟩

theorem intertwines_iff (h : l.relLabel u u') (hf : l.relHom m f f') (k : m.relLabel w w') :
    u'.Intertwines f' w' ↔ u.Intertwines f w :=
  forall₂_congr fun s _ => hf.map_le_iff (h.ev s) (k.ev s)

theorem preserves_iff (h : l.relLabel u u') (k : l.relCut U U') :
    u'.Preserves U' ↔ u.Preserves U :=
  forall_congr' fun s => (h.cell s).preserves_iff k

theorem comm_iff (h : l.relLabel u u') (k : l.relLabel v v') :
    u'.Comm v' ↔ u.Comm v :=
  forall₂_congr fun s t => (h.cell s).comm_iff (k.cell t)

end relLabel

variable (l)

theorem injective_label [F.Faithful] : Function.Injective (l.label (α := α)) :=
  fun _ _ => ((l.rel_label _).eq_iff (l.rel_label _)).mp

@[simp] theorem cell_label (u : Label X.Cut α) (s : Set α) :
    (l.label u).cell s = l.cell (u.cell s) :=
  ((l.rel_label u).cell s).eq.symm

@[simp] theorem ev_label (u : Label X.Cut α) (s : Set α) :
    (l.label u).ev s = l.cut (u.ev s) :=
  ((l.rel_label u).ev s).eq.symm

@[simp] theorem proj_label (u : Label X.Cut α) (s : Set α) :
    (l.label u).proj s = l.map l (u.proj s) :=
  ((l.rel_label u).proj s).eq.symm

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable (F) [F.RExact] [F.Scaling]

theorem push_label (u : Label X.Cut α) : u.Push F.cut (F.label u) :=
  fun s _ => ((u.rel_functor F).ev s).root_eq.symm

@[simp] theorem cell_label (u : Label X.Cut α) (s : Set α) :
    (F.label u).cell s = F.cell (u.cell s) :=
  ((u.rel_functor F).cell s).root_eq.symm

@[simp] theorem ev_label (u : Label X.Cut α) (s : Set α) :
    (F.label u).ev s = F.cut (u.ev s) :=
  (F.push_label u).ev s

@[simp] theorem proj_label (u : Label X.Cut α) (s : Set α) :
    (F.label u).proj s = F.map (u.proj s) :=
  ((u.rel_functor F).proj s).root_eq.symm

theorem injective_label [F.Faithful] : Function.Injective (F.label (X := X) (α := α)) :=
  fun _ _ => ((F.root_rel_label _).eq_iff (F.root_rel_label _)).mp

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD.Label

variable (u) (e : X ≅ₒ Y)

@[simp] theorem cell_iso (s : Set α) :
    (u.iso e).cell s = (u.cell s).iso e :=
  ((u.rel_iso e).cell s).unique ((u.cell s).rel_iso e)

@[simp] theorem ev_iso (s : Set α) :
    (u.iso e).ev s = e.hom.map (u.ev s) :=
  ((u.rel_iso e).ev s).unique (e.rel_map_cut _)

@[simp] theorem proj_iso (s : Set α) :
    (u.iso e).proj s = e.hom ∘ₒ u.proj s ∘ₒ e.symm.hom :=
  ((u.rel_iso e).proj s).eq.symm

theorem push_iso : u.Push e.hom.map (u.iso e) :=
  fun s _ => u.ev_iso e s

theorem intertwines_iso : u.Intertwines e.hom (u.iso e) :=
  fun s _ => (u.ev_iso e s).ge

theorem iso_eq_iff_intertwines (w : Label Y.Cut α) :
    u.iso e = w ↔ u.Intertwines e.hom w := by
  refine ⟨by rintro rfl; exact intertwines_iso u e, fun h => ext fun s _ => ?_⟩
  rw [ev_iso, h.map_ev, Obj.Iso.range_hom, top_inf_eq]

end OAI.NumberTheory.BSD.Label

@[xfer] theorem OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link.relLabel.iso [F.RExact] [F.Scaling]
    {e : X ≅ₒ Y} {e' : x ≅ₒ y} (h : l.relLabel u u') (k : l.relIso m e e') :
    m.relLabel (u.iso e) (u'.iso e') := by
  refine .of_rel fun s _ => ?_
  rw [Label.cell_iso, Label.cell_iso]
  exact (h.cell s).iso k

end

/-! ## Functoriality -/

section
variable {A B C D : Stage} [A.Full] [B.Full] [C.Full] [D.Full]
variable {V W X : A.Obj} {Y Y' : B.Obj} {Z : C.Obj}
variable {α : Type*} [MeasurableSpace α]

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace Link

@[simp] theorem id_label (p : Label X.Cut α) : (id X).label p = p :=
  (relLabel_iff_cell ..).mpr fun s => id_cell (p.cell s)

variable {F : AddFun A B} {G : AddFun B C}
variable [F.RExact] [F.Scaling] [G.RExact] [G.Scaling]

theorem relLabel.trans {l : F.Link X Y} {m : G.Link Y Z}
    {p : Label X.Cut α} {q : Label Y.Cut α} {r : Label Z.Cut α}
    (h : l.relLabel p q) (k : m.relLabel q r) :
    (m.comp l).relLabel p r :=
  (relLabel_iff_cell ..).mpr fun s => (h.cell s).trans (k.cell s)

@[simp] theorem comp_label (m : G.Link Y Z) (l : F.Link X Y) (p : Label X.Cut α) :
    (m.comp l).label p = m.label (l.label p) :=
  ((l.rel_label p).trans (m.rel_label _)).eq

theorem relLabel.relink {l : F.Link X Y} {p : Label X.Cut α} {q : Label Y.Cut α}
    (h : l.relLabel p q) (e : Y ≅ₒ Y') :
    (l.relink e).relLabel p (q.iso e) := by
  have hs : p.iso (.refl X) = p :=
    (p.rel_iso _).eq.symm.trans (id_label p)
  simpa only [hs, change_relink] using h.iso (l.rel_change (l.relink e))

@[simp] theorem relink_label (l : F.Link X Y) (e : Y ≅ₒ Y') (p : Label X.Cut α) :
    (l.relink e).label p = (l.label p).iso e :=
  ((l.rel_label p).relink e).eq

theorem relLabel.change {l : F.Link X Y} {p : Label X.Cut α} {q : Label Y.Cut α}
    (h : l.relLabel p q) (l' : F.Link X Y') :
    l'.relLabel p (q.iso (l.change l')) := by
  simpa only [relink_change] using h.relink (l.change l')

@[simp] theorem change_label (l : F.Link X Y) (l' : F.Link X Y') (p : Label X.Cut α) :
    (l.label p).iso (l.change l') = l'.label p :=
  ((l.rel_label p).change l').eq.symm

theorem label_eq_iso (l : F.Link X Y) (p : Label X.Cut α) :
    l.label p = (F.label p).iso l.iso := by
  simpa only [root_change] using ((F.root_rel_label p).change l).eq

end Link

section
variable (F : AddFun A B) (G : AddFun B C)
variable [F.RExact] [F.Scaling] [G.RExact] [G.Scaling]

@[simp] theorem id_label (p : Label X.Cut α) : (id A).label p = p :=
  ((id A).root_label p).symm.trans (Link.id_label p)

@[simp] theorem comp_label (p : Label X.Cut α) :
    (G.comp F).label p = G.label (F.label p) := by
  have h : (G.root (F.obj X)).comp (F.root X) = (G.comp F).root X := by
    apply Link.ext
    simp [Link.comp_iso]
    rfl
  simpa only [h, root_label] using Link.comp_label (G.root _) (F.root X) p
end

namespace Square

variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable [L.RExact] [L.Scaling] [R.RExact] [R.Scaling] [T.RExact] [T.Scaling] [S.RExact] [S.Scaling]
variable {σ : Square L R T S} {D' : D.Obj}
variable {l : L.Link X Z} {r : R.Link Y D'} {t : T.Link X Y} {s : S.Link Z D'}

theorem Compat.label (h : σ.Compat l r t s) (p : Label X.Cut α) :
    r.label (t.label p) = s.label (l.label p) := by
  rw [← Link.comp_label, h.eq, Link.pull_label, Link.comp_label]

theorem Compat.relLabel (h : σ.Compat l r t s)
    {p : Label X.Cut α} {q : Label Y.Cut α} {u : Label Z.Cut α} {v : Label D'.Cut α}
    (hl : l.relLabel p u) (ht : t.relLabel p q) :
    r.relLabel q v ↔ s.relLabel u v := by
  unfold Link.relLabel
  rw [← hl.eq, ← ht.eq, h.label]

end Square
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD.Label

@[simp] theorem iso_refl (p : Label X.Cut α) : p.iso (.refl X) = p :=
  (p.rel_iso _).eq.symm.trans (AddFun.Link.id_label p)

theorem iso_trans (p : Label X.Cut α) (e : X ≅ₒ V) (d : V ≅ₒ W) :
    p.iso (e.trans d) = (p.iso e).iso d :=
  (iso_eq_iff_intertwines ..).mpr (((p.iso e).intertwines_iso d).comp (p.intertwines_iso e))

@[simp] theorem iso_iso_symm (p : Label X.Cut α) (e : X ≅ₒ V) :
    (p.iso e).iso e.symm = p := by
  simp [← iso_trans]

@[simp] theorem iso_symm_iso (p : Label X.Cut α) (e : V ≅ₒ X) :
    (p.iso e.symm).iso e = p := by
  simp [← iso_trans]

@[simp] theorem iso_inj (p q : Label X.Cut α) (e : X ≅ₒ V) :
    p.iso e = q.iso e ↔ p = q :=
  ⟨fun h => by simpa using congrArg (·.iso e.symm) h, by rintro rfl; rfl⟩

theorem iso_eq_iff (p : Label X.Cut α) (e : X ≅ₒ V) (q : Label V.Cut α) :
    p.iso e = q ↔ p = q.iso e.symm := by
  rw [← iso_inj p _ e, iso_symm_iso]

end OAI.NumberTheory.BSD.Label

end

/-! ## Cylinders -/

section
variable {C : Stage} [C.Full] [C.Tensor] [C.TensorVol] {X X' Y Y' Z : C.Obj}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace OAI.NumberTheory.BSD.Label
open ShaFiniteness.Stage.Obj

variable {u : Label X.Cut α} {u' : Label X'.Cut α} {U : X.Cut} {f : X ⟶ₒ X'}

@[simp] theorem cell_left (u : Label X.Cut α) (Y : C.Obj) (s : Set α) :
    (u.left Y).cell s = (u.cell s).left Y :=
  Y.tensRight.cell_label u s

@[simp] theorem ev_left (u : Label X.Cut α) (Y : C.Obj) (s : Set α) :
    (u.left Y).ev s = u.ev s ⊗ₛ ⊤ := by
  rw [left, AddFun.ev_label, tensRight_cut]

@[simp] theorem proj_left (u : Label X.Cut α) (Y : C.Obj) (s : Set α) :
    (u.left Y).proj s = u.proj s ⊗ₕ Y.id := by
  rw [left, AddFun.proj_label, tensRight_map]

theorem push_left (u : Label X.Cut α) (Y : C.Obj) :
    u.Push (fun U => U ⊗ₛ ⊤) (u.left Y) :=
  fun s _ => u.ev_left Y s

theorem Intertwines.left (hu : u.Intertwines f u') (g : Y ⟶ₒ Y') :
    (u.left Y).Intertwines (f ⊗ₕ g) (u'.left Y') := by
  refine intertwines_iff_rel.mpr fun s _ => ?_
  rw [cell_left, cell_left]
  exact (hu.cell s).left g

theorem left_iso_tens (u : Label X.Cut α) (e : X ≅ₒ X') (d : Y ≅ₒ Y') :
    (u.left Y).iso (e.tens d) = (u.iso e).left Y' :=
  (iso_eq_iff_intertwines ..).mpr ((u.intertwines_iso e).left d.hom)

theorem Preserves.left (hu : u.Preserves U) (V : Y.Cut) :
    (u.left Y).Preserves (U ⊗ₛ V) := by
  intro s
  rw [cell_left]
  exact (hu s).left V

theorem Preserves.left_inf_ev (hu : u.Preserves U) (V : Y.Cut) (s : Set α) :
    (U ⊗ₛ V) ⊓ (u.left Y).ev s = (U ⊓ u.ev s) ⊗ₛ V := by
  rw [← yes_cell, cell_left]
  exact (hu s).left_inf_yes V

theorem left_preserves_iff (hY : 0 < Y.vol) :
    (u.left Y).Preserves (U ⊗ₛ ⊤) ↔ u.Preserves U := by
  have := Y.scales_tensRight.faithful hY.ne'
  rw [← tensRight_cut]
  exact (u.rel_left Y).preserves_iff (Y.tensRight.root_rel_cut _)

theorem left_injective (hY : 0 < Y.vol) :
    Function.Injective (fun u : Label X.Cut α => u.left Y) := by
  have := Y.scales_tensRight.faithful hY.ne'
  exact Y.tensRight.injective_label

@[simp] theorem cell_right (u : Label X.Cut α) (Y : C.Obj) (s : Set α) :
    (u.right Y).cell s = (u.cell s).right Y :=
  Y.tensLeft.cell_label u s

@[simp] theorem ev_right (u : Label X.Cut α) (Y : C.Obj) (s : Set α) :
    (u.right Y).ev s = ⊤ ⊗ₛ u.ev s := by
  rw [right, AddFun.ev_label, tensLeft_cut]

@[simp] theorem proj_right (u : Label X.Cut α) (Y : C.Obj) (s : Set α) :
    (u.right Y).proj s = Y.id ⊗ₕ u.proj s := by
  rw [right, AddFun.proj_label, tensLeft_map]

theorem push_right (u : Label X.Cut α) (Y : C.Obj) :
    u.Push (fun U => ⊤ ⊗ₛ U) (u.right Y) :=
  fun s _ => u.ev_right Y s

theorem Intertwines.right (hu : u.Intertwines f u') (g : Y ⟶ₒ Y') :
    (u.right Y).Intertwines (g ⊗ₕ f) (u'.right Y') := by
  refine intertwines_iff_rel.mpr fun s _ => ?_
  rw [cell_right, cell_right]
  exact (hu.cell s).right g

theorem right_iso_tens (u : Label X.Cut α) (d : Y ≅ₒ Y') (e : X ≅ₒ X') :
    (u.right Y).iso (d.tens e) = (u.iso e).right Y' :=
  (iso_eq_iff_intertwines ..).mpr ((u.intertwines_iso e).right d.hom)

theorem Preserves.right (hu : u.Preserves U) (V : Y.Cut) :
    (u.right Y).Preserves (V ⊗ₛ U) := by
  intro s
  rw [cell_right]
  exact (hu s).right V

theorem Preserves.right_inf_ev (hu : u.Preserves U) (V : Y.Cut) (s : Set α) :
    (V ⊗ₛ U) ⊓ (u.right Y).ev s = V ⊗ₛ (U ⊓ u.ev s) := by
  rw [← yes_cell, cell_right]
  exact (hu s).right_inf_yes V

theorem right_preserves_iff (hY : 0 < Y.vol) :
    (u.right Y).Preserves (⊤ ⊗ₛ U) ↔ u.Preserves U := by
  have := Y.scales_tensLeft.faithful hY.ne'
  rw [← tensLeft_cut]
  exact (u.rel_right Y).preserves_iff (Y.tensLeft.root_rel_cut _)

theorem right_injective (hY : 0 < Y.vol) :
    Function.Injective (fun u : Label X.Cut α => u.right Y) := by
  have := Y.scales_tensLeft.faithful hY.ne'
  exact Y.tensLeft.injective_label

theorem comm_left_right (u : Label X.Cut α) (v : Label Y.Cut β) :
    (u.left Y).Comm (v.right X) := by
  intro s t
  rw [cell_left, cell_right]
  exact Cell.comm_left_right ..

theorem ev_left_inf_ev_right (u : Label X.Cut α) (v : Label Y.Cut β)
    (s : Set α) (t : Set β) :
    (u.left Y).ev s ⊓ (v.right X).ev t = u.ev s ⊗ₛ v.ev t := by
  unfold ev
  rw [cell_left, cell_right]
  exact Cell.yes_left_inf_yes_right ..

@[simp] theorem left_braid (p : Label X.Cut α) (Y : C.Obj) :
    (p.left Y).iso (X.braid Y) = p.right Y := by
  refine ext fun s _ => ?_
  simp

@[simp] theorem right_braid (q : Label Y.Cut α) (X : C.Obj) :
    (q.right X).iso (X.braid Y) = q.left X := by
  refine ext fun s _ => ?_
  simp

theorem left_left_assoc (p : Label X.Cut α) (Y Z : C.Obj) :
    ((p.left Y).left Z).iso (X.assoc Y Z) = p.left (Y ⊗ₒ Z) := by
  refine ext fun s _ => ?_
  simp

theorem right_left_assoc (q : Label Y.Cut α) (X Z : C.Obj) :
    ((q.right X).left Z).iso (X.assoc Y Z) = (q.left Z).right X := by
  refine ext fun s _ => ?_
  simp

theorem right_assoc (r : Label Z.Cut α) (X Y : C.Obj) :
    (r.right (X ⊗ₒ Y)).iso (X.assoc Y Z) = (r.right Y).right X := by
  refine ext fun s _ => ?_
  simp

@[simp] theorem left_unitRight (p : Label X.Cut α) :
    (p.left _).iso X.unitRight = p := by
  refine ext fun s _ => ?_
  simp

@[simp] theorem right_unitLeft (p : Label X.Cut α) :
    (p.right _).iso X.unitLeft = p := by
  refine ext fun s _ => ?_
  simp

end OAI.NumberTheory.BSD.Label

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {D : Stage} [D.Full] [D.Tensor] [D.TensorVol] {x y : D.Obj}
variable {F : AddFun C D} [F.RExact] [F.Scaling] [F.Monoidal]
variable {l : F.Link X x} {m : F.Link Y y}

@[xfer] theorem relLabel.left {u : Label X.Cut α} {u' : Label x.Cut α}
    (h : l.relLabel u u') (m : F.Link Y y) :
    (l.tens m).relLabel (u.left Y) (u'.left y) := by
  refine .of_rel fun s _ => ?_
  rw [Label.cell_left, Label.cell_left]
  exact (h.cell s).left m

@[xfer] theorem relLabel.right {u : Label Y.Cut α} {u' : Label y.Cut α}
    (h : m.relLabel u u') (l : F.Link X x) :
    (l.tens m).relLabel (u.right X) (u'.right x) := by
  refine .of_rel fun s _ => ?_
  rw [Label.cell_right, Label.cell_right]
  exact (h.cell s).right l

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

end

/-! ## Range and laws -/

section
variable {C D : Stage} [C.Full] [D.Full]
variable {X Y : C.Obj} {x : D.Obj} {F : AddFun C D} [F.RExact] {l : F.Link X x}
variable {α : Type*} [MeasurableSpace α] {u : Label X.Cut α} {u' : Label x.Cut α}
variable {U : X.Cut} {U' : x.Cut} {c : ℝ}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable (F) in
omit [F.RExact] in
theorem exists_pos_scales [F.Scaling] [F.Faithful] : ∃ c, 0 < c ∧ F.Scales c := by
  obtain ⟨c,h⟩ := F.exists_scales
  rcases h.nonneg.eq_or_lt with rfl|hc
  · refine ⟨1, zero_lt_one, zero_le_one, fun X => ?_⟩
    have e : len (⊤ : (F.obj X).Cut) = 0 := (h.vol_obj _).trans (zero_mul _)
    have b : (⊤ : X.Cut) = ⊥ := F.injective_cut (by rw [F.cut_top, F.cut_bot]; exact len_eq_zero.mp e)
    have z : X.vol = 0 := len_eq_zero.mpr b
    rw [z, mul_zero]; exact e
  · exact ⟨_, hc, h⟩

namespace Link

theorem exists_relLabel [F.Scaling] [F.Faithful]
    (h : ∀ s, MeasurableSet s → ∃ U, l.relCut U (u'.ev s)) : ∃ u, l.relLabel u u' := by
  obtain ⟨c,hc,k⟩ := F.exists_pos_scales
  obtain ⟨u,rfl⟩ := Label.exists_embed (y := u') (l.embed_of_scales k) hc h
  exact ⟨_, .of_push (u.embed_spec _)⟩

theorem surjective_label [F.Scaling] [F.Faithful] [F.Full] (l : F.Link X x) :
    Function.Surjective (l.label (α := α)) := by
  intro u'
  refine exists_relLabel fun s _ => ?_
  obtain ⟨p,hp⟩ := l.surjective_cell (u'.cell s)
  exact ⟨_, relCell.yes hp⟩

namespace relLabel

theorem mass_of_scales (h : l.relLabel u u') (k : F.Scales c) :
    u'.mass = ENNReal.ofReal c • u.mass := by
  have := k.scaling
  exact h.push.mass_of_grade (l.embed_of_scales k).toGrade

theorem law_of_scales (h : l.relLabel u u') (k : F.Scales c) (hc : 0 < c) :
    u'.law = u.law := by
  have := k.scaling
  exact h.push.law_of_grade (l.embed_of_scales k).toGrade hc

theorem law [F.Scaling] [F.Faithful] (h : l.relLabel u u') : u'.law = u.law :=
  let ⟨_, hc, k⟩ := F.exists_pos_scales
  h.law_of_scales k hc

theorem massOn_of_scales (h : l.relLabel u u') (hU : l.relCut U U') (hu : u.Preserves U)
    (k : F.Scales c) :
    u'.massOn U' = ENNReal.ofReal c • u.massOn U := by
  rw [← hU.eq, h.unique (of_push (u.embed_spec (l.embed_of_scales k)))]
  exact hu.massOn_embed _

variable [F.Vol]

theorem mass (h : l.relLabel u u') : u'.mass = u.mass := by
  rw [h.mass_of_scales F.scales_one, ENNReal.ofReal_one, one_smul]

theorem law_of_vol (h : l.relLabel u u') : u'.law = u.law :=
  h.law_of_scales F.scales_one zero_lt_one

theorem massOn (h : l.relLabel u u') (hU : l.relCut U U') (hu : u.Preserves U) :
    u'.massOn U' = u.massOn U := by
  rw [h.massOn_of_scales hU hu F.scales_one, ENNReal.ofReal_one, one_smul]

end relLabel
end Link
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD.Label

section
variable (u)

@[simp] theorem mass_iso (e : X ≅ₒ Y) : (u.iso e).mass = u.mass :=
  (u.rel_iso e).mass

@[simp] theorem law_iso (e : X ≅ₒ Y) : (u.iso e).law = u.law :=
  (u.rel_iso e).law

variable [C.Tensor] [C.TensorVol]

theorem mass_left (Y : C.Obj) : (u.left Y).mass = ENNReal.ofReal Y.vol • u.mass :=
  (u.rel_left Y).mass_of_scales Y.scales_tensRight

theorem mass_right (Y : C.Obj) : (u.right Y).mass = ENNReal.ofReal Y.vol • u.mass :=
  (u.rel_right Y).mass_of_scales Y.scales_tensLeft

theorem law_left (hY : 0 < Y.vol) : (u.left Y).law = u.law :=
  (u.rel_left Y).law_of_scales Y.scales_tensRight hY

theorem law_right (hY : 0 < Y.vol) : (u.right Y).law = u.law :=
  (u.rel_right Y).law_of_scales Y.scales_tensLeft hY

end

theorem Preserves.massOn_iso (hu : u.Preserves U) (e : X ≅ₒ Y) :
    (u.iso e).massOn (e.hom.map U) = u.massOn U :=
  (u.rel_iso e).massOn (e.rel_map_cut _) hu

variable [C.Tensor] [C.TensorVol]

theorem Preserves.massOn_left (hu : u.Preserves U) (V : Y.Cut) :
    (u.left Y).massOn (U ⊗ₛ V) = ENNReal.ofReal (len V) • u.massOn U := by
  ext s
  rw [(hu.left V).massOn_apply, hu.left_inf_ev, Obj.Cut.len_tens, mul_comm,
    ENNReal.ofReal_mul (len_nonneg _), Measure.smul_apply, hu.massOn_apply, smul_eq_mul]

theorem Preserves.massOn_right (hu : u.Preserves U) (V : Y.Cut) :
    (u.right Y).massOn (V ⊗ₛ U) = ENNReal.ofReal (len V) • u.massOn U := by
  ext s
  rw [(hu.right V).massOn_apply, hu.right_inf_ev, Obj.Cut.len_tens,
    ENNReal.ofReal_mul (len_nonneg _), Measure.smul_apply, hu.massOn_apply, smul_eq_mul]

end OAI.NumberTheory.BSD.Label
end
